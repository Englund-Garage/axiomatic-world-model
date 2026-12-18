#!/usr/bin/env python3
"""Rosetta numerical cross-checks (NumPy / SciPy) for QITFoundation Milestone 2 & Tier-1 TCB bridge modules:

1. QITFoundation/Postulates/Uncertainty.lean          (Robertson-Schrodinger, Heisenberg, Pauli saturation)
2. QITFoundation/Postulates/Lindblad.lean             (GKSL generator, expm vs solve_ivp, open Ehrenfest, qubit AD)
3. QITFoundation/Bosonic/Gaussian.lean                (omegaMatrix, symplectic maps, Sigma + i*Omega >= 0, squeezed saturation)
4. QITFoundation/Optics/Scattering.lean               (Redheffer star product, Halmos SVD unitary dilation, Caves bound)
5. QITFoundation/Bosonic/GaussianBridge.lean          (AxQM pure state -> GaussianState 1, shared Lindblad/attenuator eta, no-CCR vs squeezer)
6. QITFoundation/Thermodynamics/Boltzmann.lean        (Gibbs stationary density, Boltzmann temperature inversion, Johnson-Nyquist scaling)
7. QITFoundation/Electromagnetism/{ChargeContinuity,Maxwell3D}.lean (Ehrenfest KCL, 3D Maxwell PDEs, continuity, Euler-Lagrange 4-div)
"""

from __future__ import annotations

import argparse
import math
import os
import pathlib
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("rosetta_checks.py refuses to run with -O / PYTHONOPTIMIZE enabled")

import numpy as np
from scipy import integrate, linalg


RNG = np.random.default_rng(20261214)
TOL = 1e-10


def _require(cond: bool, msg: str = "Rosetta numerical cross-check failed") -> None:
    if not cond:
        raise AssertionError(msg)


def _random_hermitian(d: int) -> np.ndarray:
    m = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
    return 0.5 * (m + m.conj().T)


def _random_unitary(d: int) -> np.ndarray:
    z = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    phase = np.where(np.abs(diag) > 0, diag / np.abs(diag), 1.0 + 0j)
    return q * phase


def check_uncertainty() -> None:
    # 1. Exact Pauli saturation witness on |0> (mirrors VacuityAudit pair 9)
    sigma_x = np.array([[0, 1], [1, 0]], dtype=complex)
    sigma_y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sigma_z = np.array([[1, 0], [0, -1]], dtype=complex)
    ket0 = np.array([1.0, 0.0], dtype=complex)

    def stats(psi: np.ndarray, a: np.ndarray, b: np.ndarray) -> tuple[float, float, float, float]:
        exp_a = float(np.real(np.vdot(psi, a @ psi)))
        exp_b = float(np.real(np.vdot(psi, b @ psi)))
        var_a = float(np.real(np.vdot(psi, (a @ a) @ psi))) - exp_a**2
        var_b = float(np.real(np.vdot(psi, (b @ b) @ psi))) - exp_b**2
        anticomm = a @ b + b @ a
        cov = 0.5 * float(np.real(np.vdot(psi, anticomm @ psi))) - exp_a * exp_b
        icomm = 1j * (a @ b - b @ a)
        comm_term = 0.5 * float(np.real(np.vdot(psi, icomm @ psi)))
        return var_a, var_b, cov, comm_term

    va, vb, cov, comm = stats(ket0, sigma_x, sigma_y)
    _require(math.isclose(va, 1.0, abs_tol=TOL), "Pauli X variance mismatch")
    _require(math.isclose(vb, 1.0, abs_tol=TOL), "Pauli Y variance mismatch")
    _require(math.isclose(cov, 0.0, abs_tol=TOL), "Pauli X,Y covariance mismatch")
    _require(math.isclose(comm, -1.0, abs_tol=TOL), "Pauli X,Y commutator mismatch")
    _require(math.isclose(va * vb, cov**2 + comm**2, abs_tol=TOL), "Pauli saturation mismatch")

    # Eigenstate check: var_z(|0>) == 0; identical observables (X, X) on |0> give cov = 1, comm = 0
    vz, _, _, _ = stats(ket0, sigma_z, sigma_x)
    _require(math.isclose(vz, 0.0, abs_tol=TOL), "Eigenstate variance nonzero")
    vx, vx2, cov_xx, comm_xx = stats(ket0, sigma_x, sigma_x)
    _require(math.isclose(vx, 1.0, abs_tol=TOL) and math.isclose(vx2, 1.0, abs_tol=TOL), "Self variance mismatch")
    _require(math.isclose(cov_xx, 1.0, abs_tol=TOL), "Self covariance mismatch")
    _require(math.isclose(comm_xx, 0.0, abs_tol=TOL), "Self commutator nonzero")

    # 2. Random pure states & observables across dimensions
    for d in (2, 3, 4, 6):
        for _ in range(25):
            psi = RNG.normal(size=d) + 1j * RNG.normal(size=d)
            psi /= np.linalg.norm(psi)
            a = _random_hermitian(d)
            b = _random_hermitian(d)
            va, vb, cov, comm = stats(psi, a, b)
            _require(va >= -TOL and vb >= -TOL, "Negative variance")
            _require(va * vb + TOL >= cov**2 + comm**2, "Robertson-Schrodinger violated")
            _require(math.sqrt(max(va, 0.0)) * math.sqrt(max(vb, 0.0)) + TOL >= abs(comm), "Heisenberg violated")


def _gksl_generator(h: np.ndarray, jumps: list[np.ndarray], x: np.ndarray) -> np.ndarray:
    res = -1j * (h @ x - x @ h)
    for l_op in jumps:
        ld_l = l_op.conj().T @ l_op
        res = res + (l_op @ x @ l_op.conj().T - 0.5 * (ld_l @ x + x @ ld_l))
    return res


def _gksl_dual(h: np.ndarray, jumps: list[np.ndarray], y: np.ndarray) -> np.ndarray:
    res = 1j * (h @ y - y @ h)
    for l_op in jumps:
        ld_l = l_op.conj().T @ l_op
        res = res + (l_op.conj().T @ y @ l_op - 0.5 * (ld_l @ y + y @ ld_l))
    return res


def _gksl_superop_matrix(h: np.ndarray, jumps: list[np.ndarray]) -> np.ndarray:
    d = h.shape[0]
    ident = np.eye(d, dtype=complex)
    mat = -1j * (np.kron(h, ident) - np.kron(ident, h.T))
    for l_op in jumps:
        ld_l = l_op.conj().T @ l_op
        mat = mat + (
            np.kron(l_op, l_op.conj())
            - 0.5 * (np.kron(ld_l, ident) + np.kron(ident, ld_l.T))
        )
    return mat


def _assert_density_matrix(rho: np.ndarray, label: str = "state") -> None:
    _require(
        float(np.linalg.norm(rho - rho.conj().T)) < TOL,
        f"{label}: Hermiticity failed",
    )
    _require(abs(complex(np.trace(rho)) - 1.0) < TOL, f"{label}: Trace preservation failed")
    _require(
        float(np.min(np.linalg.eigvalsh(0.5 * (rho + rho.conj().T)))) >= -TOL,
        f"{label}: Positivity failed",
    )


def check_lindblad() -> None:
    # 1. General finite-dim GKSL structural theorems + expm vs solve_ivp + open Ehrenfest
    for d in (2, 3, 4):
        h = _random_hermitian(d)
        jumps = [RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d)) for _ in range(3)]
        rho0_raw = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
        rho0 = rho0_raw @ rho0_raw.conj().T
        rho0 /= np.trace(rho0)
        obs = _random_hermitian(d)

        gen_rho = _gksl_generator(h, jumps, rho0)
        _require(abs(np.trace(gen_rho)) < TOL, "trace_generator failed")
        _require(np.linalg.norm(_gksl_dual(h, jumps, np.eye(d, dtype=complex))) < TOL, "dualGenerator_one failed")
        _require(
            np.linalg.norm(_gksl_generator(h, jumps, rho0).conj().T - _gksl_generator(h, jumps, rho0.conj().T)) < TOL,
            "generator_adjoint failed",
        )
        _require(
            np.linalg.norm(_gksl_dual(h, jumps, obs).conj().T - _gksl_dual(h, jumps, obs.conj().T)) < TOL,
            "dualGenerator_adjoint failed",
        )

        lhs_dual = np.trace(gen_rho @ obs)
        rhs_dual = np.trace(rho0 @ _gksl_dual(h, jumps, obs))
        _require(abs(lhs_dual - rhs_dual) < TOL, "trace_dualGenerator_eq failed")

        # Closed-system limit (0 jumps): dualObs(A) == i [H, A]
        icomm = 1j * (h @ obs - obs @ h)
        _require(np.linalg.norm(_gksl_dual(h, [], obs) - icomm) < TOL, "Closed-system limit failed")
        # Non-Lindblad negative check: identity-shifted generator violates tr(L(rho)) == 0
        shifted_gen = gen_rho + 0.25 * rho0
        _require(abs(np.trace(shifted_gen)) > 0.2, "Traceful counterexample failed")

        # Superoperator semigroup via expm matches solve_ivp ODE integration
        l_mat = _gksl_superop_matrix(h, jumps)
        t_eval = 0.75
        rho_expm = (linalg.expm(t_eval * l_mat) @ rho0.reshape(-1)).reshape(d, d)

        def rhs(_t: float, y_flat: np.ndarray) -> np.ndarray:
            return _gksl_generator(h, jumps, y_flat.reshape(d, d)).reshape(-1)

        sol = integrate.solve_ivp(rhs, (0.0, t_eval), rho0.reshape(-1), rtol=1e-11, atol=1e-13)
        _require(sol.success, f"solve_ivp failed: {sol.message}")
        rho_ode = sol.y[:, -1].reshape(d, d)
        _require(np.linalg.norm(rho_expm - rho_ode) < 1e-9, "expm vs solve_ivp mismatch")
        _assert_density_matrix(rho_expm, f"GKSL expm d={d}")
        _assert_density_matrix(rho_ode, f"GKSL solve_ivp d={d}")

        # Trace-distance contraction for pairs of distinct states at t >= 0
        sigma0_raw = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
        sigma0 = sigma0_raw @ sigma0_raw.conj().T
        sigma0 /= np.trace(sigma0)
        sigma_expm = (linalg.expm(t_eval * l_mat) @ sigma0.reshape(-1)).reshape(d, d)
        _assert_density_matrix(sigma_expm, f"GKSL expm sigma d={d}")
        dist0 = 0.5 * float(np.sum(np.linalg.svdvals(rho0 - sigma0)))
        dist_t = 0.5 * float(np.sum(np.linalg.svdvals(rho_expm - sigma_expm)))
        _require(dist_t <= dist0 + TOL, f"GKSL trace-distance contraction violated: {dist_t} > {dist0}")

        # Open-system Ehrenfest derivative check via central difference
        dt = 1e-6
        rho_p = (linalg.expm((t_eval + dt) * l_mat) @ rho0.reshape(-1)).reshape(d, d)
        rho_m = (linalg.expm((t_eval - dt) * l_mat) @ rho0.reshape(-1)).reshape(d, d)
        d_exp_num = float(np.real(np.trace((rho_p - rho_m) @ obs))) / (2.0 * dt)
        d_exp_exact = float(np.real(np.trace(rho_expm @ _gksl_dual(h, jumps, obs))))
        _require(abs(d_exp_num - d_exp_exact) < 1e-7, "Open Ehrenfest derivative mismatch")

    # 2. Qubit amplitude damping semigroup == adMat(1 - exp(-gamma * t))
    gamma = 1.35
    t_val = 0.9
    sigma_minus = np.array([[0, math.sqrt(gamma)], [0, 0]], dtype=complex)
    l_ad = _gksl_superop_matrix(np.zeros((2, 2), dtype=complex), [sigma_minus])
    p = 1.0 - math.exp(-gamma * t_val)
    k0 = np.array([[1.0, 0.0], [0.0, math.sqrt(1.0 - p)]], dtype=complex)
    k1 = np.array([[0.0, math.sqrt(p)], [0.0, 0.0]], dtype=complex)

    rho_ex = np.array([[0.25, 0.2 - 0.1j], [0.2 + 0.1j, 0.75]], dtype=complex)
    rho_semi = (linalg.expm(t_val * l_ad) @ rho_ex.reshape(-1)).reshape(2, 2)
    rho_ad = k0 @ rho_ex @ k0.conj().T + k1 @ rho_ex @ k1.conj().T
    _require(np.linalg.norm(rho_semi - rho_ad) < TOL, "Qubit AD semigroup != Kraus adMat")


def _omega_matrix(n: int) -> np.ndarray:
    ident = np.eye(n)
    zeros = np.zeros((n, n))
    return np.block([[zeros, ident], [-ident, zeros]])


def _assert_valid_gaussian(cov: np.ndarray, n: int) -> None:
    omega = _omega_matrix(n)
    _require(np.linalg.norm(cov - cov.T) < TOL, "Covariance not symmetric")
    unc = cov.astype(complex) + 1j * omega.astype(complex)
    _require(np.linalg.norm(unc - unc.conj().T) < TOL, "Uncertainty matrix not Hermitian")
    eigs_unc = np.linalg.eigvalsh(unc)
    eigs_cov = np.linalg.eigvalsh(cov)
    _require(np.min(eigs_unc) >= -TOL, f"Sigma + i Omega failed PSD: {np.min(eigs_unc)}")
    _require(np.min(eigs_cov) > 0.0, f"Sigma not strictly positive definite: {np.min(eigs_cov)}")


def check_gaussian() -> None:
    for n in (1, 2, 3):
        omega = _omega_matrix(n)
        _require(np.linalg.norm(omega @ omega + np.eye(2 * n)) < TOL, "omega^2 != -I")

        vac = np.eye(2 * n)
        _assert_valid_gaussian(vac, n)

        nu = 1.0 + RNG.uniform(0.0, 3.0, size=n)
        therm = np.block([[np.diag(nu), np.zeros((n, n))], [np.zeros((n, n)), np.diag(nu)]])
        _assert_valid_gaussian(therm, n)

        # Unphysical covariance (sub-vacuum uncertainty) fails Sigma + i Omega >= 0 (eigenvalue -1/2)
        unc_bad = 0.5 * np.eye(2 * n) + 1j * omega
        _require(np.min(np.linalg.eigvalsh(unc_bad)) < -0.1, "Sub-vacuum counterexample failed to violate PSD")

    # Single-mode squeezer, phase shifter, and Robertson-Schrodinger saturation
    r = 0.85
    phi = 0.42
    s_sq = np.diag([math.exp(-r), math.exp(r)])
    s_rot = np.array([[math.cos(phi), math.sin(phi)], [-math.sin(phi), math.cos(phi)]])
    omega1 = _omega_matrix(1)
    _require(np.linalg.norm(s_sq @ omega1 @ s_sq.T - omega1) < TOL, "Squeezer not symplectic")
    _require(np.linalg.norm(s_rot @ omega1 @ s_rot.T - omega1) < TOL, "Phase shifter not symplectic")

    s_comb = s_rot @ s_sq
    _require(np.linalg.norm(s_comb @ omega1 @ s_comb.T - omega1) < TOL, "Symplectic composition failed")

    # Non-orthogonal symplectic inverse check: s_comb^T != inv(s_comb) because s_sq squeezes axes
    s_comb_inv = -omega1 @ s_comb.T @ omega1
    _require(np.linalg.norm(np.linalg.inv(s_comb) - s_comb.T) > 0.5, "Non-orthogonal fixture unexpectedly orthogonal")
    _require(np.linalg.norm(s_comb_inv @ omega1 @ s_comb_inv.T - omega1) < TOL, "Non-orthogonal symplectic inverse not symplectic")
    _require(np.linalg.norm(s_comb_inv @ s_comb - np.eye(2)) < TOL, "Non-orthogonal symplectic inverse left-inverse mismatch")
    _require(np.linalg.norm(s_comb @ s_comb_inv - np.eye(2)) < TOL, "Non-orthogonal symplectic inverse right-inverse mismatch")

    cov_sq = s_sq @ np.eye(2) @ s_sq.T
    _assert_valid_gaussian(cov_sq, 1)
    _require(math.isclose(cov_sq[0, 0] * cov_sq[1, 1] - cov_sq[0, 1] ** 2, 1.0, abs_tol=TOL), "Squeezed saturation failed")
    cov_comb_out = s_comb @ cov_sq @ s_comb.T
    _assert_valid_gaussian(cov_comb_out, 1)
    d0_comb = np.array([0.45, -0.85])
    d_comb_in = np.array([-0.3, 0.7])
    d_comb_out = d0_comb + s_comb @ d_comb_in
    _require(np.linalg.norm((-s_comb_inv @ d0_comb + s_comb_inv @ d_comb_out) - d_comb_in) < TOL, "Non-orthogonal symplecticMap inverse mean mismatch")
    _require(np.linalg.norm(s_comb_inv @ cov_comb_out @ s_comb_inv.T - cov_sq) < TOL, "Non-orthogonal symplecticMap inverse cov mismatch")

    # Beam splitter symplectic matrix on 2 modes
    theta = 0.63
    r_bs = np.array([[math.cos(theta), -math.sin(theta)], [math.sin(theta), math.cos(theta)]])
    s_bs = np.block([[r_bs, np.zeros((2, 2))], [np.zeros((2, 2)), r_bs]])
    omega2 = _omega_matrix(2)
    _require(np.linalg.norm(s_bs @ omega2 @ s_bs.T - omega2) < TOL, "BS not symplectic")

    cov_bs_in = np.diag([math.exp(-1.2), 1.4, math.exp(1.2), 1.4])
    cov_bs_out = s_bs @ cov_bs_in @ s_bs.T
    _assert_valid_gaussian(cov_bs_out, 2)
    s_bs_inv = -omega2 @ s_bs.T @ omega2
    _require(np.linalg.norm(s_bs_inv @ omega2 @ s_bs_inv.T - omega2) < TOL, "Symplectic inverse not symplectic")
    _require(np.linalg.norm(s_bs_inv @ s_bs - np.eye(4)) < TOL, "Symplectic inverse left-inverse mismatch")
    d0_bs = np.array([0.4, -0.7, 1.1, -0.3])
    d_bs_in = np.array([-0.2, 0.5, 0.9, 1.3])
    d_bs_out = d0_bs + s_bs @ d_bs_in
    _require(np.linalg.norm((-s_bs_inv @ d0_bs + s_bs_inv @ d_bs_out) - d_bs_in) < TOL, "symplecticMap inverse mean mismatch")
    _require(np.linalg.norm(s_bs_inv @ cov_bs_out @ s_bs_inv.T - cov_bs_in) < TOL, "symplecticMap inverse cov mismatch")

    # Thermal attenuator convex combination verified against independent 4-mode symplectic BS marginal
    eta = 0.37
    d_sig = np.array([1.2, -0.4, 0.8, 0.3])
    d_env = np.array([-0.5, 0.9, 0.1, -1.4])
    cov_env = np.diag([2.5, 1.8, 2.5, 1.8])
    d_att = math.sqrt(eta) * d_sig + math.sqrt(1.0 - eta) * d_env
    cov_att = eta * cov_bs_out + (1.0 - eta) * cov_env
    _assert_valid_gaussian(cov_att, 2)

    # Independent 4-mode symplectic beam-splitter on (q_sig, q_env, p_sig, p_env) with marginal on (q_sig, p_sig)
    bs_block = np.block([
        [math.sqrt(eta) * np.eye(2), math.sqrt(1.0 - eta) * np.eye(2)],
        [-math.sqrt(1.0 - eta) * np.eye(2), math.sqrt(eta) * np.eye(2)],
    ])
    s_joint = np.block([[bs_block, np.zeros((4, 4))], [np.zeros((4, 4)), bs_block]])
    omega4 = _omega_matrix(4)
    _require(np.linalg.norm(s_joint @ omega4 @ s_joint.T - omega4) < TOL, "4-mode BS not symplectic")

    # Pack signal (indices [0,1,4,5]) and env (indices [2,3,6,7]) into 4-mode joint state
    sig_idx = [0, 1, 4, 5]
    env_idx = [2, 3, 6, 7]
    d_joint = np.zeros(8)
    d_joint[sig_idx] = d_sig
    d_joint[env_idx] = d_env
    cov_joint = np.zeros((8, 8))
    cov_joint[np.ix_(sig_idx, sig_idx)] = cov_bs_out
    cov_joint[np.ix_(env_idx, env_idx)] = cov_env

    d_joint_out = s_joint @ d_joint
    cov_joint_out = s_joint @ cov_joint @ s_joint.T
    _require(np.linalg.norm(d_att - d_joint_out[sig_idx]) < TOL, "Thermal attenuator mean mismatch")
    _require(
        np.linalg.norm(cov_att - cov_joint_out[np.ix_(sig_idx, sig_idx)]) < TOL,
        "Thermal attenuator cov mismatch",
    )
    cov_att_swapped = (1.0 - eta) * cov_bs_out + eta * cov_env
    _require(np.linalg.norm(cov_att - cov_att_swapped) > 0.2, "Transmissivity swap check failed")
    d_att_swapped = math.sqrt(1.0 - eta) * d_sig + math.sqrt(eta) * d_env
    _require(np.linalg.norm(d_att - d_att_swapped) > 0.2, "Mean transmissivity swap check failed")

    # Multi-mode unitaryToSymplectic U(M) -> Sp(2M, R), M=3..4 lattice embeddings,
    # and PassiveLossyChannel (T, L) Stinespring dilation + cascading (Issue #10)
    def _unitary_to_symplectic(u_mat: np.ndarray) -> np.ndarray:
        return np.block([[u_mat.real, -u_mat.imag], [u_mat.imag, u_mat.real]])

    m_modes = 3
    omega3 = _omega_matrix(m_modes)
    u1 = _random_unitary(m_modes)
    u2 = _random_unitary(m_modes)
    s_u1 = _unitary_to_symplectic(u1)
    s_u2 = _unitary_to_symplectic(u2)
    _require(np.linalg.norm(s_u1 @ omega3 @ s_u1.T - omega3) < TOL, "unitaryToSymplectic M=3 not symplectic")
    _require(np.linalg.norm(s_u1.T @ s_u1 - np.eye(2 * m_modes)) < TOL, "unitaryToSymplectic M=3 not orthogonal")
    _require(np.linalg.norm(s_u1 @ omega3 - omega3 @ s_u1) < TOL, "unitaryToSymplectic M=3 does not commute with Omega")
    _require(
        np.linalg.norm(_unitary_to_symplectic(u1 @ u2) - (s_u1 @ s_u2)) < TOL,
        "unitaryToSymplectic composition mismatch",
    )
    _require(
        np.linalg.norm(_unitary_to_symplectic(u1.conj().T) - s_u1.T) < TOL,
        "unitaryToSymplectic adjoint/transpose mismatch",
    )

    u_bs_complex = np.array(
        [[math.cos(theta), -math.sin(theta)], [math.sin(theta), math.cos(theta)]],
        dtype=complex,
    )
    _require(
        np.linalg.norm(s_bs - _unitary_to_symplectic(u_bs_complex)) < TOL,
        "beamSplitterSymplectic != unitaryToSymplectic",
    )
    u_ps_complex = np.array([[np.exp(-1j * phi)]], dtype=complex)
    _require(
        np.linalg.norm(s_rot - _unitary_to_symplectic(u_ps_complex)) < TOL,
        "phaseShifter != unitaryToSymplectic",
    )
    # Directional coupler unitary & interleaved (q0, p0, q1, p1) equivalence (LeanEDA bridge)
    eta_dc = 0.64
    c_dc, s_dc_amp = math.sqrt(eta_dc), math.sqrt(1.0 - eta_dc)
    u_dc = np.array([[c_dc, 1j * s_dc_amp], [1j * s_dc_amp, c_dc]], dtype=complex)
    _require(np.linalg.norm(u_dc.conj().T @ u_dc - np.eye(2)) < TOL, "Directional coupler not unitary")
    s_dc = _unitary_to_symplectic(u_dc)
    _require(np.linalg.norm(s_dc @ omega2 @ s_dc.T - omega2) < TOL, "Directional coupler not symplectic")
    # Reindex ModeIdx 2 (q0, q1, p0, p1) -> interleaved (q0, p0, q1, p1)
    idx_inter = [0, 2, 1, 3]
    s_dc_inter_expected = np.array(
        [
            [c_dc, 0.0, 0.0, -s_dc_amp],
            [0.0, c_dc, s_dc_amp, 0.0],
            [0.0, -s_dc_amp, c_dc, 0.0],
            [s_dc_amp, 0.0, 0.0, c_dc],
        ]
    )
    _require(
        np.linalg.norm(s_dc[np.ix_(idx_inter, idx_inter)] - s_dc_inter_expected) < TOL,
        "Directional coupler interleaved reindex mismatch",
    )

    # Multi-mode PassiveLossyChannel from Stinespring dilation U = [[T, L], [R, Q]] (M=3, E1=2, E2=3)
    e1_modes = 2
    u_dil1 = _random_unitary(m_modes + e1_modes)
    t1 = u_dil1[:m_modes, :m_modes]
    l1 = u_dil1[:m_modes, m_modes:]
    x1 = _unitary_to_symplectic(t1)
    y1 = _unitary_to_symplectic(l1)
    omega_e1 = _omega_matrix(e1_modes)
    _require(np.linalg.norm(t1 @ t1.conj().T + l1 @ l1.conj().T - np.eye(m_modes)) < TOL, "Dilation T T^H + L L^H != I")
    _require(np.linalg.norm(x1 @ omega3 @ x1.T + y1 @ omega_e1 @ y1.T - omega3) < TOL, "Passive channel CCR mismatch")
    _require(np.linalg.norm(x1 @ x1.T + y1 @ y1.T - np.eye(2 * m_modes)) < TOL, "Passive channel vacuum norm mismatch")

    u_dil2 = _random_unitary(m_modes + m_modes)
    t2 = u_dil2[:m_modes, :m_modes]
    l2 = u_dil2[:m_modes, m_modes:]
    x2 = _unitary_to_symplectic(t2)
    y2 = _unitary_to_symplectic(l2)
    _require(np.linalg.norm(x2 @ omega3 @ x2.T + y2 @ omega3 @ y2.T - omega3) < TOL, "Channel 2 CCR mismatch")

    # Non-trivial 3-mode signal and (E1=2, E2=3) bona-fide Gaussian states
    d_sig3 = np.array([0.4, -1.1, 0.2, 0.9, -0.5, 0.7])
    s_sq3 = np.diag([math.exp(-0.5), math.exp(0.3), math.exp(-0.2), math.exp(0.5), math.exp(-0.3), math.exp(0.2)])
    cov_sig3 = s_u1 @ (s_sq3 @ s_sq3.T) @ s_u1.T
    _assert_valid_gaussian(cov_sig3, m_modes)

    d_env1 = np.array([-0.3, 0.6, 0.8, -0.2])
    cov_env1 = np.diag([1.6, 2.3, 1.6, 2.3])
    cov_env1[0, 2] = cov_env1[2, 0] = 0.25
    _assert_valid_gaussian(cov_env1, e1_modes)

    d_env2 = np.array([0.2, -0.4, 0.1, 0.5, -0.7, 0.3])
    cov_env2 = np.diag([1.4, 1.9, 1.2, 1.4, 1.9, 1.2])
    cov_env2[1, 4] = cov_env2[4, 1] = -0.15
    _assert_valid_gaussian(cov_env2, m_modes)

    # Vacuum fixed point of PassiveLossyChannel
    cov_vac_out = x1 @ np.eye(2 * m_modes) @ x1.T + y1 @ np.eye(2 * e1_modes) @ y1.T
    _require(np.linalg.norm(cov_vac_out - np.eye(2 * m_modes)) < TOL, "Passive channel failed vacuum invariance")

    # Sequential propagation c2(c1(g_sig3, g_env1), g_env2)
    d_mid = x1 @ d_sig3 + y1 @ d_env1
    cov_mid = x1 @ cov_sig3 @ x1.T + y1 @ cov_env1 @ y1.T
    _assert_valid_gaussian(cov_mid, m_modes)
    d_seq = x2 @ d_mid + y2 @ d_env2
    cov_seq = x2 @ cov_mid @ x2.T + y2 @ cov_env2 @ y2.T
    _assert_valid_gaussian(cov_seq, m_modes)

    # Exact cascaded channel (c2.cascade c1) acting on g_env1.tensor g_env2
    # Quadrature ordering for E1 + E2 matches modeIdxSumEquiv: ((q1,q2), (p1,p2)) vs ((q1,p1), (q2,p2))
    x_casc = x2 @ x1
    y_blk = np.hstack([x2 @ y1, y2])
    cov_tensor = np.block([[cov_env1, np.zeros((2 * e1_modes, 2 * m_modes))], [np.zeros((2 * m_modes, 2 * e1_modes)), cov_env2]])
    omega_tensor = np.block([[omega_e1, np.zeros((2 * e1_modes, 2 * m_modes))], [np.zeros((2 * m_modes, 2 * e1_modes)), omega3]])
    _require(np.linalg.norm(x_casc @ omega3 @ x_casc.T + y_blk @ omega_tensor @ y_blk.T - omega3) < TOL, "Cascade CCR mismatch")
    _require(np.linalg.norm(x_casc @ x_casc.T + y_blk @ y_blk.T - np.eye(2 * m_modes)) < TOL, "Cascade passive mismatch")
    d_casc = x_casc @ d_sig3 + y_blk @ np.concatenate([d_env1, d_env2])
    cov_casc = x_casc @ cov_sig3 @ x_casc.T + y_blk @ cov_tensor @ y_blk.T
    _require(np.linalg.norm(d_casc - d_seq) < TOL, "Cascade mean != sequential propagation")
    _require(np.linalg.norm(cov_casc - cov_seq) < TOL, "Cascade cov != sequential propagation")

    # Explicit global ModeIdx (E1 + E2) block ordering: [q_E1, q_E2, p_E1, p_E2]
    # Independently assemble d_env_block and cov_env_block directly in global q/p block order
    q1_mean, p1_mean = d_env1[:e1_modes], d_env1[e1_modes:]
    q2_mean, p2_mean = d_env2[:m_modes], d_env2[m_modes:]
    d_env_block = np.concatenate([q1_mean, q2_mean, p1_mean, p2_mean])
    c1_qq = cov_env1[:e1_modes, :e1_modes]
    c1_qp = cov_env1[:e1_modes, e1_modes:]
    c1_pq = cov_env1[e1_modes:, :e1_modes]
    c1_pp = cov_env1[e1_modes:, e1_modes:]
    c2_qq = cov_env2[:m_modes, :m_modes]
    c2_qp = cov_env2[:m_modes, m_modes:]
    c2_pq = cov_env2[m_modes:, :m_modes]
    c2_pp = cov_env2[m_modes:, m_modes:]
    cov_env_block = np.block(
        [
            [c1_qq, np.zeros((e1_modes, m_modes)), c1_qp, np.zeros((e1_modes, m_modes))],
            [np.zeros((m_modes, e1_modes)), c2_qq, np.zeros((m_modes, e1_modes)), c2_qp],
            [c1_pq, np.zeros((e1_modes, m_modes)), c1_pp, np.zeros((e1_modes, m_modes))],
            [np.zeros((m_modes, e1_modes)), c2_pq, np.zeros((m_modes, e1_modes)), c2_pp],
        ]
    )
    # Permute Y columns from env-major [q_E1, p_E1, q_E2, p_E2] to global block [q_E1, q_E2, p_E1, p_E2]
    perm_sum_inv = (
        list(range(0, e1_modes))
        + list(range(2 * e1_modes, 2 * e1_modes + m_modes))
        + list(range(e1_modes, 2 * e1_modes))
        + list(range(2 * e1_modes + m_modes, 2 * (e1_modes + m_modes)))
    )
    y_glob = y_blk[:, perm_sum_inv]
    omega_e12 = _omega_matrix(e1_modes + m_modes)
    _require(
        np.linalg.norm(x_casc @ omega3 @ x_casc.T + y_glob @ omega_e12 @ y_glob.T - omega3) < TOL,
        "Global ModeIdx(E1+E2) cascade CCR mismatch",
    )
    _require(
        np.linalg.norm(x_casc @ x_casc.T + y_glob @ y_glob.T - np.eye(2 * m_modes)) < TOL,
        "Global ModeIdx(E1+E2) cascade passive mismatch",
    )
    d_casc_glob = x_casc @ d_sig3 + y_glob @ d_env_block
    cov_casc_glob = x_casc @ cov_sig3 @ x_casc.T + y_glob @ cov_env_block @ y_glob.T
    _require(
        np.linalg.norm(d_casc_glob - d_seq) < TOL,
        "Global ModeIdx(E1+E2) cascade mean mismatch",
    )
    _require(
        np.linalg.norm(cov_casc_glob - cov_seq) < TOL,
        "Global ModeIdx(E1+E2) cascade cov mismatch",
    )

    # Non-normal counterexample: T^H T + L^H L = I_2 holds, yet T T^H + L L^H != I_2 and CCR fails!
    t_bad = np.array([[0.0, 1.0], [0.0, 0.0]], dtype=complex)
    l_bad = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
    _require(np.linalg.norm(t_bad.conj().T @ t_bad + l_bad.conj().T @ l_bad - np.eye(2)) < TOL, "Counterexample T^H T + L^H L mismatch")
    x_bad = _unitary_to_symplectic(t_bad)
    y_bad = _unitary_to_symplectic(l_bad)
    cov_bad_vac = x_bad @ np.eye(4) @ x_bad.T + y_bad @ np.eye(4) @ y_bad.T
    _require(np.min(np.linalg.eigvalsh(cov_bad_vac + 1j * omega2)) < -0.5, "Non-normal left-isometry failed to violate CCR/bona-fide")

    # 4-mode embedded phase shifter, squeezer, beam splitter, MZI interference, and spectators
    m4 = 4
    omega4_modes = _omega_matrix(m4)

    def _embed_modes(modes: list[int], s_sub: np.ndarray) -> np.ndarray:
        r_m = len(modes)
        s_out = np.eye(2 * m4)
        idx = [k for k in modes] + [m4 + k for k in modes]
        _require(s_sub.shape == (2 * r_m, 2 * r_m), "Embedded block shape mismatch")
        s_out[np.ix_(idx, idx)] = s_sub
        return s_out

    def _rot_mat(theta_val: float) -> np.ndarray:
        return np.array([[math.cos(theta_val), -math.sin(theta_val)], [math.sin(theta_val), math.cos(theta_val)]])

    def _bs_4_symp(theta_val: float) -> np.ndarray:
        r_mat = _rot_mat(theta_val)
        return np.block([[r_mat, np.zeros((2, 2))], [np.zeros((2, 2)), r_mat]])

    theta_1, phi_mzi, theta_2 = 0.37, 0.85, 0.61
    s_bs1_4 = _embed_modes([1, 3], _bs_4_symp(theta_1))
    s_ps1_4 = _embed_modes([1], np.array([[math.cos(phi_mzi), math.sin(phi_mzi)], [-math.sin(phi_mzi), math.cos(phi_mzi)]]))
    s_bs2_4 = _embed_modes([1, 3], _bs_4_symp(theta_2))
    s_mzi_4 = s_bs2_4 @ s_ps1_4 @ s_bs1_4

    # Independently assembled 2-mode MZI unitary U_mzi = R(theta2) diag(e^{-i phi}, 1) R(theta1)
    u_mzi_2 = (
        np.array([[math.cos(theta_2), -math.sin(theta_2)], [math.sin(theta_2), math.cos(theta_2)]], dtype=complex)
        @ np.diag([np.exp(-1j * phi_mzi), 1.0 + 0j])
        @ np.array([[math.cos(theta_1), -math.sin(theta_1)], [math.sin(theta_1), math.cos(theta_1)]], dtype=complex)
    )
    s_mzi_expected = np.eye(2 * m4)
    s_mzi_expected[np.ix_([1, 3, 5, 7], [1, 3, 5, 7])] = _unitary_to_symplectic(u_mzi_2)
    _require(np.linalg.norm(s_mzi_4 - s_mzi_expected) < TOL, "MZI transfer matrix mismatch")
    for name_s, mat_s in (("embedPhaseShifter", s_ps1_4), ("embedBeamSplitter", s_bs2_4), ("4-mode MZI", s_mzi_4)):
        _require(np.linalg.norm(mat_s @ omega4_modes @ mat_s.T - omega4_modes) < TOL, f"{name_s} not symplectic")
        _require(math.isclose(float(np.linalg.det(mat_s)), 1.0, abs_tol=TOL), f"{name_s} det != 1")

    # Propagate displaced product state: check addressed complex output amplitudes AND spectator invariance
    d_in_4 = np.array([0.4, -0.7, 1.1, 0.3, -0.2, 0.9, -0.6, 0.5])
    cov_in_4 = np.diag([1.5, 1.2, 1.8, 1.4, 1.5, 1.2, 1.8, 1.4])
    _assert_valid_gaussian(cov_in_4, m4)
    d_out_4 = s_mzi_4 @ d_in_4
    cov_out_4 = s_mzi_4 @ cov_in_4 @ s_mzi_4.T
    _assert_valid_gaussian(cov_out_4, m4)

    alpha_in_13 = np.array([d_in_4[1] + 1j * d_in_4[5], d_in_4[3] + 1j * d_in_4[7]])
    alpha_out_expected = u_mzi_2 @ alpha_in_13
    alpha_out_13 = np.array([d_out_4[1] + 1j * d_out_4[5], d_out_4[3] + 1j * d_out_4[7]])
    _require(np.linalg.norm(alpha_out_13 - alpha_out_expected) < TOL, "MZI displaced amplitude mismatch")
    spec_idx = [0, 2, 4, 6]
    _require(np.linalg.norm(d_out_4[spec_idx] - d_in_4[spec_idx]) < TOL, "MZI mutated spectator mode mean")
    _require(
        np.linalg.norm(cov_out_4[np.ix_(spec_idx, spec_idx)] - cov_in_4[np.ix_(spec_idx, spec_idx)]) < TOL,
        "MZI mutated spectator mode cov",
    )

    # Separate squeezer primitive: check addressed quadrature variances AND spectator modes on vacuum
    r_sq = 0.6
    s_sq_4_k1 = _embed_modes([1], np.diag([math.exp(-r_sq), math.exp(r_sq)]))
    _require(np.linalg.norm(s_sq_4_k1 @ omega4_modes @ s_sq_4_k1.T - omega4_modes) < TOL, "embedSqueezer not symplectic")
    _require(math.isclose(float(np.linalg.det(s_sq_4_k1)), 1.0, abs_tol=TOL), "embedSqueezer det != 1")
    cov_sq_out = s_sq_4_k1 @ np.eye(2 * m4) @ s_sq_4_k1.T
    _assert_valid_gaussian(cov_sq_out, m4)
    _require(math.isclose(cov_sq_out[1, 1], math.exp(-2.0 * r_sq), abs_tol=TOL), "embedSqueezer q1 variance mismatch")
    _require(math.isclose(cov_sq_out[5, 5], math.exp(2.0 * r_sq), abs_tol=TOL), "embedSqueezer p1 variance mismatch")
    for k_spec in (0, 2, 3):
        _require(math.isclose(cov_sq_out[k_spec, k_spec], 1.0, abs_tol=TOL), "embedSqueezer spectator q variance != 1")
        _require(math.isclose(cov_sq_out[m4 + k_spec, m4 + k_spec], 1.0, abs_tol=TOL), "embedSqueezer spectator p variance != 1")

    # Disjoint gates commute while overlapping gates fail to commute
    s_bs_02 = _embed_modes([0, 2], _bs_4_symp(0.45))
    _require(np.linalg.norm(s_bs_02 @ s_bs2_4 - s_bs2_4 @ s_bs_02) < TOL, "Disjoint embedModes failed to commute")
    _require(np.linalg.norm(s_sq_4_k1 @ s_bs1_4 - s_bs1_4 @ s_sq_4_k1) > 0.1, "Overlapping gates unexpectedly commuted")


def _random_passive_matrix(dim: int, max_sv: float = 0.9) -> np.ndarray:
    u = _random_unitary(dim)
    v = _random_unitary(dim)
    svals = RNG.uniform(0.0, max_sv, size=dim)
    return u @ np.diag(svals) @ v


def _redheffer(a: np.ndarray, b: np.ndarray, m: int, n: int, p: int) -> np.ndarray:
    a11, a12 = a[:m, :m], a[:m, m:]
    a21, a22 = a[m:, :m], a[m:, m:]
    b11, b12 = b[:n, :n], b[:n, n:]
    b21, b22 = b[n:, :n], b[n:, n:]

    d1 = np.linalg.inv(np.eye(n, dtype=complex) - b11 @ a22)
    d2 = np.linalg.inv(np.eye(n, dtype=complex) - a22 @ b11)
    s11 = a11 + a12 @ d1 @ b11 @ a21
    s12 = a12 @ d1 @ b12
    s21 = b21 @ d2 @ a21
    s22 = b22 + b21 @ d2 @ a22 @ b12
    _require(
        s11.shape == (m, m) and s12.shape == (m, p) and s21.shape == (p, m) and s22.shape == (p, p),
        "Unexpected Redheffer block shape",
    )
    return np.block([[s11, s12], [s21, s22]])


def _caves_added_noise(
    p_vec: np.ndarray,
    q_vec: np.ndarray,
    n_th: np.ndarray,
    m_th: np.ndarray,
) -> float:
    return 0.5 * (
        float(np.sum(np.abs(p_vec) ** 2 * (2.0 * n_th + 1.0)))
        + float(np.sum(np.abs(q_vec) ** 2 * (2.0 * m_th + 1.0)))
    )


def check_scattering() -> None:
    # 1. Redheffer passivity & losslessness closure + Schur adjoint invariance
    for m, n, p in ((1, 1, 1), (2, 1, 3), (2, 2, 2)):
        a_pass = _random_passive_matrix(m + n, max_sv=0.85)
        b_pass = _random_passive_matrix(n + p, max_sv=0.85)
        # Schur passivity equivalence I - M^H M >= 0 <-> I - M M^H >= 0
        _require(np.min(np.linalg.eigvalsh(np.eye(m + n) - a_pass.conj().T @ a_pass)) >= -TOL, "Passivity M^H M failed")
        _require(np.min(np.linalg.eigvalsh(np.eye(m + n) - a_pass @ a_pass.conj().T)) >= -TOL, "Passivity M M^H failed")

        c_pass = _redheffer(a_pass, b_pass, m, n, p)
        eigs_c = np.linalg.eigvalsh(np.eye(m + p) - c_pass.conj().T @ c_pass)
        _require(np.min(eigs_c) >= -TOL, f"Redheffer passivity failed: {np.min(eigs_c)}")

        # Independent internal-wave linear solve (verifies all 4 Redheffer blocks & order)
        def _check_wave_solve(net_a: np.ndarray, net_b: np.ndarray, cascaded: np.ndarray) -> None:
            a11, a12 = net_a[:m, :m], net_a[:m, m:]
            a21, a22 = net_a[m:, :m], net_a[m:, m:]
            b11, b12 = net_b[:n, :n], net_b[:n, n:]
            b21, b22 = net_b[n:, :n], net_b[n:, n:]
            loop_sys = np.block([[np.eye(n, dtype=complex), -a22], [-b11, np.eye(n, dtype=complex)]])
            for idx in range(m + p):
                vin = np.zeros(m + p, dtype=complex)
                vin[idx] = 1.0
                a_in, b_in = vin[:m], vin[m:]
                rhs_waves = np.concatenate([a21 @ a_in, b12 @ b_in])
                uw = np.linalg.solve(loop_sys, rhs_waves)
                u_wave, w_wave = uw[:n], uw[n:]
                vout_expected = np.concatenate([a11 @ a_in + a12 @ w_wave, b21 @ u_wave + b22 @ b_in])
                _require(np.linalg.norm(cascaded @ vin - vout_expected) < TOL, "Internal-wave Redheffer mismatch")

        _check_wave_solve(a_pass, b_pass, c_pass)

        # Lossless unitary cascade
        a_unit = _random_unitary(m + n)
        b_unit = _random_unitary(n + p)
        if np.linalg.cond(np.eye(n) - a_unit[m:, m:] @ b_unit[:n, :n]) < 1e6:
            c_unit = _redheffer(a_unit, b_unit, m, n, p)
            _require(np.linalg.norm(c_unit.conj().T @ c_unit - np.eye(m + p)) < TOL, "Redheffer unitarity failed")
            _check_wave_solve(a_unit, b_unit, c_unit)

    # Singular loop rejection check (matches singular_loop_redheffer?_none in Scattering.lean)
    a_sing = np.array([[0.0, 0.0], [1.0, 1.0]], dtype=complex)
    b_sing = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
    sing_raised = False
    try:
        _redheffer(a_sing, b_sing, 1, 1, 1)
    except np.linalg.LinAlgError:
        sing_raised = True
    _require(sing_raised, "Singular Redheffer loop failed to raise LinAlgError")

    # Passive negative check: gain matrix 2*I fails I - M^H M >= 0
    m_gain = 2.0 * np.eye(2, dtype=complex)
    _require(np.min(np.linalg.eigvalsh(np.eye(2) - m_gain.conj().T @ m_gain)) < -2.0, "Gain matrix failed passive rejection")

    # 2. Halmos SVD unitary dilation
    for dim in (1, 2, 4):
        s_mat = _random_passive_matrix(dim, max_sv=0.95)
        u, svals, vh = np.linalg.svd(s_mat)
        _require(np.max(svals) <= 1.0 + TOL, "Passive matrix singular value > 1")
        tvals = np.sqrt(np.maximum(0.0, 1.0 - svals**2))
        d_s = np.diag(svals)
        d_t = np.diag(tvals)
        c_block = np.block([[d_s, -d_t], [d_t, d_s]])
        u_l = np.block([[u, np.zeros((dim, dim))], [np.zeros((dim, dim)), np.eye(dim)]])
        v_r = np.block([[vh, np.zeros((dim, dim))], [np.zeros((dim, dim)), np.eye(dim)]])
        w = u_l @ c_block @ v_r
        _require(np.linalg.norm(w.conj().T @ w - np.eye(2 * dim)) < TOL, "Halmos W^H W != I")
        _require(np.linalg.norm(w @ w.conj().T - np.eye(2 * dim)) < TOL, "Halmos W W^H != I")
        _require(np.linalg.norm(w[:dim, :dim] - s_mat) < TOL, "Halmos upper-left block mismatch")

    # 3. Caves (1982) exact saturating & finite-temperature cases + cross-module Gaussian normalization check
    # 3a. Exact zero-temperature attenuator (|g|^2 = eta, |p_0|^2 = 1 - eta, n_th = 0)
    eta = 0.37
    p_att = np.array([math.sqrt(1.0 - eta)], dtype=complex)
    q_empty = np.zeros(0, dtype=complex)
    added_vac_att = _caves_added_noise(p_att, q_empty, np.array([0.0]), np.zeros(0))
    _require(
        math.isclose(added_vac_att, 0.5 * (1.0 - eta), abs_tol=TOL),
        f"Exact vacuum attenuator Caves noise mismatch: {added_vac_att}",
    )
    # Cross-module consistency with Gaussian.lean thermalAttenuator (vacuum variance = 1 vs half-quantum = 1/2):
    gauss_vac_added_cov = (1.0 - eta) * 1.0
    _require(
        math.isclose(2.0 * added_vac_att, gauss_vac_added_cov, abs_tol=TOL),
        "Gaussian vacuum attenuator added variance != 2 * Caves added output noise",
    )

    # 3b. Exact thermal attenuator (n_th > 0): matches Gaussian pureThermalAttenuator (nu = 2*n_th + 1)
    n_occ = 0.65
    added_th_att = _caves_added_noise(p_att, q_empty, np.array([n_occ]), np.zeros(0))
    expected_th_att = 0.5 * (1.0 - eta) * (2.0 * n_occ + 1.0)
    _require(
        math.isclose(added_th_att, expected_th_att, abs_tol=TOL),
        f"Exact thermal attenuator Caves noise mismatch: {added_th_att} vs {expected_th_att}",
    )
    gauss_th_added_cov = (1.0 - eta) * (2.0 * n_occ + 1.0)
    _require(
        math.isclose(2.0 * added_th_att, gauss_th_added_cov, abs_tol=TOL),
        "Gaussian thermal attenuator added variance != 2 * Caves thermal added noise",
    )

    # 3c. Exact zero-temperature & thermal linear amplifier (G > 1, |q_0|^2 = G - 1)
    gain_amp = 2.5
    p_empty = np.zeros(0, dtype=complex)
    q_amp = np.array([math.sqrt(gain_amp - 1.0)], dtype=complex)
    added_vac_amp = _caves_added_noise(p_empty, q_amp, np.zeros(0), np.array([0.0]))
    _require(
        math.isclose(added_vac_amp, 0.5 * (gain_amp - 1.0), abs_tol=TOL),
        "Exact vacuum amplifier output added noise mismatch",
    )
    _require(
        math.isclose(added_vac_amp / gain_amp, 0.5 * (1.0 - 1.0 / gain_amp), abs_tol=TOL),
        "Exact vacuum amplifier input-referred Caves bound mismatch",
    )

    m_occ = 0.40
    added_th_amp = _caves_added_noise(p_empty, q_amp, np.zeros(0), np.array([m_occ]))
    expected_th_amp = 0.5 * (gain_amp - 1.0) * (2.0 * m_occ + 1.0)
    _require(
        math.isclose(added_th_amp, expected_th_amp, abs_tol=TOL),
        f"Exact thermal amplifier noise mismatch: {added_th_amp} vs {expected_th_amp}",
    )
    _require(added_th_amp > added_vac_amp + 0.1, "Thermal idler failed to increase amplifier noise above quantum limit")

    # 3d. General multi-port mixed-port CCR sweep across lossy (<1), unity (=1), and gain (>1) regimes
    for gain in (0.4, 1.0, 2.5, 10.0):
        # Construct valid CCR coupling |g|^2 + sum|p|^2 - sum|q|^2 = 1
        g = complex(math.sqrt(gain), 0.0)
        p_extra = np.array([0.2 + 0.1j, -0.05j])
        sum_p = float(np.sum(np.abs(p_extra) ** 2))
        if gain + sum_p >= 1.0:
            sum_q_needed = gain + sum_p - 1.0
            p_vec = p_extra
        else:
            sum_q_needed = 0.05
            p_vec = np.sqrt(1.0 - gain + sum_q_needed) * np.array([1.0 + 0j, 0.0 + 0j])
        q_vec = np.array([math.sqrt(0.6 * sum_q_needed), math.sqrt(0.4 * sum_q_needed)], dtype=complex)
        _require(
            math.isclose(abs(g) ** 2 + np.sum(np.abs(p_vec) ** 2) - np.sum(np.abs(q_vec) ** 2), 1.0, abs_tol=TOL),
            "Multi-port CCR constraint failed",
        )

        n_th = np.array([0.0, 0.35])
        m_th = np.array([0.0, 0.25])
        added_out = _caves_added_noise(p_vec, q_vec, n_th, m_th)
        _require(added_out + TOL >= 0.5 * abs(1.0 - gain), "Caves output bound violated")
        _require(added_out / gain + TOL >= 0.5 * abs(1.0 - 1.0 / gain), "Caves input-referred bound violated")


def _single_mode_sigma_from_pure_state(
    psi: np.ndarray, q_op: np.ndarray, p_op: np.ndarray
) -> tuple[np.ndarray, float]:
    exp_q = float(np.real(np.vdot(psi, q_op @ psi)))
    exp_p = float(np.real(np.vdot(psi, p_op @ psi)))
    var_q = float(np.real(np.vdot(psi, (q_op @ q_op) @ psi))) - exp_q**2
    var_p = float(np.real(np.vdot(psi, (p_op @ p_op) @ psi))) - exp_p**2
    cov_qp = 0.5 * float(np.real(np.vdot(psi, (q_op @ p_op + p_op @ q_op) @ psi))) - exp_q * exp_p
    icomm = 1j * (q_op @ p_op - p_op @ q_op)
    icomm_exp = float(np.real(np.vdot(psi, icomm @ psi)))
    sigma = np.array([[var_q, cov_qp], [cov_qp, var_p]], dtype=float)
    return sigma, icomm_exp


def check_gaussian_bridge() -> None:
    """Cross-check QITFoundation/Bosonic/GaussianBridge.lean (G1, G2, G3)."""
    omega1 = np.array([[0.0, 1.0], [-1.0, 0.0]], dtype=float)

    # G1: Exact Pauli witness on |0> (uncorrelated) AND correlated witness Q=X, P=X+Y (cov_qp = +1)
    sigma_x = np.array([[0, 1], [1, 0]], dtype=complex)
    sigma_y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    ket0 = np.array([1.0, 0.0], dtype=complex)
    sig_pauli, icomm_pauli = _single_mode_sigma_from_pure_state(ket0, sigma_x, sigma_y)
    _require(math.isclose(abs(icomm_pauli), 2.0, abs_tol=TOL), "Pauli Bridge G1 |<i[Q,P]>| mismatch")
    _require(np.allclose(sig_pauli, np.eye(2), atol=TOL), "Pauli Bridge G1 covariance mismatch")
    eigs_pauli = np.linalg.eigvalsh(sig_pauli + 1j * omega1)
    _require(math.isclose(float(eigs_pauli[0]), 0.0, abs_tol=TOL), "Pauli Bridge G1 saturation mismatch")

    sig_corr, icomm_corr = _single_mode_sigma_from_pure_state(ket0, sigma_x, sigma_x + sigma_y)
    _require(math.isclose(abs(icomm_corr), 2.0, abs_tol=TOL), "Correlated Bridge G1 |<i[Q,P]>| mismatch")
    _require(
        math.isclose(float(sig_corr[0, 1]), 1.0, abs_tol=TOL),
        f"Correlated Bridge G1 signed cross-covariance mismatch: {sig_corr[0, 1]}",
    )
    _require(
        np.allclose(sig_corr, np.array([[1.0, 1.0], [1.0, 2.0]]), atol=TOL),
        f"Correlated Bridge G1 covariance matrix mismatch: {sig_corr}",
    )
    eigs_corr = np.linalg.eigvalsh(sig_corr + 1j * omega1)
    _require(
        math.isclose(float(eigs_corr[0]), 0.0, abs_tol=TOL),
        "Correlated Bridge G1 saturation mismatch",
    )

    sig_neg, icomm_neg = _single_mode_sigma_from_pure_state(ket0, sigma_x, sigma_y - sigma_x)
    _require(math.isclose(abs(icomm_neg), 2.0, abs_tol=TOL), "Neg-correlated Bridge G1 |<i[Q,P]>| mismatch")
    _require(
        math.isclose(float(sig_neg[0, 1]), -1.0, abs_tol=TOL),
        f"Neg-correlated Bridge G1 signed cross-covariance mismatch: {sig_neg[0, 1]}",
    )
    _require(
        np.allclose(sig_neg, np.array([[1.0, -1.0], [-1.0, 2.0]]), atol=TOL),
        f"Neg-correlated Bridge G1 covariance matrix mismatch: {sig_neg}",
    )
    eigs_neg = np.linalg.eigvalsh(sig_neg + 1j * omega1)
    _require(
        math.isclose(float(eigs_neg[0]), 0.0, abs_tol=TOL),
        "Neg-correlated Bridge G1 saturation mismatch",
    )

    # G1: Random finite-dimensional states rescaled to |<i[Q,P]>| >= 2 yield bona-fide GaussianState 1
    checked = 0
    for d in (2, 3, 5):
        for _ in range(15):
            psi = RNG.normal(size=d) + 1j * RNG.normal(size=d)
            psi /= np.linalg.norm(psi)
            q_op = _random_hermitian(d)
            p_op = _random_hermitian(d)
            _, icomm_raw = _single_mode_sigma_from_pure_state(psi, q_op, p_op)
            if abs(icomm_raw) < 1e-4:
                continue
            scale = math.sqrt(2.5 / abs(icomm_raw))
            sig, icomm_scaled = _single_mode_sigma_from_pure_state(psi, scale * q_op, scale * p_op)
            _require(abs(icomm_scaled) >= 2.0 - TOL, "Bridge G1 rescaled commutator below 2")
            _require(sig[0, 0] > 0.0, "Bridge G1 sigma_qq not strictly positive")
            det_sig = float(sig[0, 0] * sig[1, 1] - sig[0, 1] ** 2)
            _require(det_sig + TOL >= 1.0, "Bridge G1 determinant bound violated")
            eigs = np.linalg.eigvalsh(sig + 1j * omega1)
            _require(float(np.min(eigs)) >= -TOL, f"Bridge G1 Sigma+i*Omega not PSD: {eigs}")
            checked += 1
    _require(checked >= 30, "Bridge G1 random sample coverage too small")

    # G2: Shared survival transmittance eta = exp(-lam * t) between Gaussian thermalAttenuator and AxQM dampedRho
    rho0 = np.array([[0.25, 0.2 + 0.15j], [0.2 - 0.15j, 0.75]], dtype=complex)
    sig_in = np.array([[1.0, 0.8], [0.8, 1.64]], dtype=float)
    sig_env = 3.0 * np.eye(2)
    l_ad = np.array([[0.0, 1.0], [0.0, 0.0]], dtype=complex)
    for lam, t_val in ((0.0, 1.2), (0.7, 0.0), (0.85, 1.3), (1.9, 0.65)):
        eta = math.exp(-(lam * t_val))
        _require(0.0 < eta <= 1.0 + TOL, f"Bridge G2 survival transmittance out of (0,1]: {eta}")
        sig_out = eta * sig_in + (1.0 - eta) * sig_env
        eigs_out = np.linalg.eigvalsh(sig_out + 1j * omega1)
        _require(float(np.min(eigs_out)) >= -TOL, "Bridge G2 attenuated Gaussian not bona fide")

        # AxQM.Concrete.dampedRho analytic formula & Kraus operators
        sqrt_eta = math.sqrt(eta)
        sqrt_loss = math.sqrt(max(0.0, 1.0 - eta))
        k0 = np.array([[1.0, 0.0], [0.0, sqrt_eta]], dtype=complex)
        k1 = np.array([[0.0, sqrt_loss], [0.0, 0.0]], dtype=complex)
        _require(
            np.allclose(k0.conj().T @ k0 + k1.conj().T @ k1, np.eye(2), atol=TOL),
            "Bridge G2 Kraus completeness failed",
        )
        rho_t = k0 @ rho0 @ k0.conj().T + k1 @ rho0 @ k1.conj().T
        _require(
            math.isclose(float(np.real(rho_t[1, 1])), eta * float(np.real(rho0[1, 1])), abs_tol=TOL),
            "Bridge G2 excited population decay mismatch",
        )
        # Independent ODE integration of Lindblad master equation
        super_l = _gksl_superop_matrix(np.zeros((2, 2), dtype=complex), [math.sqrt(lam) * l_ad])
        rho_ode = (linalg.expm(t_val * super_l) @ rho0.reshape(-1, order="F")).reshape((2, 2), order="F")
        _require(np.allclose(rho_t, rho_ode, atol=TOL), "Bridge G2 Kraus vs Lindblad ODE mismatch")
        # Compare full attenuated covariance matrix entry-by-entry against qubit ODE survival fraction
        eta_from_qubit = float(np.real(rho_ode[1, 1])) / float(np.real(rho0[1, 1]))
        expected_sig_out = eta_from_qubit * sig_in + (1.0 - eta_from_qubit) * sig_env
        _require(
            np.allclose(sig_out, expected_sig_out, atol=TOL),
            f"Bridge G2 full covariance vs Lindblad survival mismatch: {sig_out} vs {expected_sig_out}",
        )

    # G3: Finite-dimensional no-CCR vs symplectic squeezer saturation (matching Lean singleModeSqueezer r = diag(exp(-r), exp(r)))
    for d in (1, 2, 3, 5):
        a_mat = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
        b_mat = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
        comm = a_mat @ b_mat - b_mat @ a_mat
        _require(abs(np.trace(comm)) < TOL, "Finite-dim commutator trace nonzero")
        _require(not np.allclose(comm, np.eye(d), atol=1e-6), "Finite-dim CCR unexpectedly satisfied")
    for r in (-1.2, 0.0, 0.75, 1.5):
        sq = np.diag([math.exp(-r), math.exp(r)])
        _require(np.allclose(sq @ omega1 @ sq.T, omega1, atol=TOL), "Bridge G3 squeezer not symplectic")
        sig_sq = sq @ np.eye(2) @ sq.T
        _require(
            math.isclose(float(sig_sq[0, 0]), math.exp(-2.0 * r), rel_tol=TOL, abs_tol=0.0)
            and math.isclose(float(sig_sq[1, 1]), math.exp(2.0 * r), rel_tol=TOL, abs_tol=0.0),
            f"Bridge G3 squeezed quadrature orientation mismatch at r={r}: {np.diag(sig_sq)}",
        )
        _require(
            math.isclose(sig_sq[0, 0] * sig_sq[1, 1] - sig_sq[0, 1] ** 2, 1.0, rel_tol=TOL, abs_tol=0.0),
            "Bridge G3 squeezed saturation mismatch",
        )


def _boltzmann_temperature(e0: float, e1: float, k_b: float, p_ground: float) -> float:
    return (e1 - e0) / (k_b * math.log(p_ground / (1.0 - p_ground)))


def _gibbs_two_level_density(e0: float, e1: float, k_b: float, temp: float) -> np.ndarray:
    denom = k_b * temp
    if denom == 0.0:
        # Matches Lean's totalized real division x / 0 = 0 -> exp(0) / (exp(0) + exp(0)) = 1/2
        return np.diag([0.5, 0.5])
    # Subtract energies BEFORE dividing by kB*T to preserve exact shift invariance for large offsets
    delta = (e1 - e0) / denom
    if delta >= 0.0:
        e_neg = math.exp(-delta)
        z = 1.0 + e_neg
        return np.diag([1.0 / z, e_neg / z])
    e_pos = math.exp(delta)
    z = e_pos + 1.0
    return np.diag([e_pos / z, 1.0 / z])


def _johnson_nyquist_noise_sq(k_b: float, temp: float, bw: float, r_ohm: float) -> float:
    s_i = 4.0 * k_b * temp / r_ohm
    return s_i * bw


def check_boltzmann() -> None:
    """Cross-check QITFoundation/Thermodynamics/Boltzmann.lean (T1-T5)."""
    # T1: Unconditional normalization, large common energy shift invariance at non-unit kB*T, and kB*T=0
    rho_shifted = _gibbs_two_level_density(1e15, 1e15 + 1.0, 1.0, 0.3)
    rho_unshifted = _gibbs_two_level_density(0.0, 1.0, 1.0, 0.3)
    _require(
        math.isclose(float(np.trace(rho_shifted)), 1.0, rel_tol=TOL, abs_tol=0.0),
        "Boltzmann T1 shifted Gibbs density trace != 1",
    )
    _require(
        np.allclose(rho_shifted, rho_unshifted, rtol=TOL, atol=0.0),
        "Boltzmann T1 energy-shift invariance violated",
    )
    rho_zero_kt = _gibbs_two_level_density(0.0, 1.0, 1.0, 0.0)
    _require(
        np.allclose(rho_zero_kt, np.diag([0.5, 0.5]), rtol=TOL, atol=0.0),
        "Boltzmann T1 totalized kB*T=0 density mismatch",
    )

    # T2: Permitted inverted-population (negative-temperature) regime 0 < p < 1/2
    t_inv = _boltzmann_temperature(0.0, 1.0, 1.0, 0.25)
    _require(t_inv < 0.0, "Boltzmann T2 inverted population should yield T < 0")
    rho_inv = _gibbs_two_level_density(0.0, 1.0, 1.0, t_inv)
    _require(
        math.isclose(float(np.trace(rho_inv)), 1.0, rel_tol=TOL, abs_tol=0.0)
        and np.allclose(rho_inv, np.diag([0.25, 0.75]), rtol=TOL, atol=0.0),
        "Boltzmann T2 inverted-population stationary density mismatch",
    )

    # T3-T5: Non-inverted thermal regime (E0 < E1, 1/2 < p < 1) with strict relative tolerances
    k_b_si = 1.380649e-23
    cases = [
        (0.0, 1.0, 1.0, 0.75, 1e6, 50.0, 100.0),
        (-0.5, 2.3, 0.4, 0.62, 2.5e3, 120.0, 470.0),
        (0.0, 1.5e-21, k_b_si, 0.85, 1e9, 1e3, 1e4),
    ]
    for e0, e1, k_b, p, bw, r1, r2 in cases:
        temp = _boltzmann_temperature(e0, e1, k_b, p)
        _require(temp > 0.0, "Boltzmann T3 temperature not strictly positive")
        thermal_energy = (e1 - e0) / math.log(p / (1.0 - p))
        _require(
            math.isclose(k_b * temp, thermal_energy, rel_tol=TOL, abs_tol=0.0),
            "Boltzmann T3 kB*T != boltzmannThermalEnergy",
        )
        rho_gibbs = _gibbs_two_level_density(e0, e1, k_b, temp)
        _require(
            math.isclose(float(np.trace(rho_gibbs)), 1.0, rel_tol=TOL, abs_tol=0.0),
            "Boltzmann T1/T2 Gibbs density trace != 1",
        )
        _require(
            np.allclose(rho_gibbs, np.diag([p, 1.0 - p]), rtol=TOL, atol=0.0),
            "Boltzmann T2 Gibbs density != diag(p, 1-p)",
        )
        noise1 = _johnson_nyquist_noise_sq(k_b, temp, bw, r1)
        noise2 = _johnson_nyquist_noise_sq(k_b, temp, bw, r2)
        expected1 = 4.0 * thermal_energy * bw / r1
        _require(noise1 > 0.0 and noise2 > 0.0, "Boltzmann T4 noise variance not positive")
        _require(
            math.isclose(noise1, expected1, rel_tol=TOL, abs_tol=0.0),
            f"Boltzmann T4 Johnson-Nyquist variance mismatch: {noise1} vs {expected1}",
        )
        _require(noise2 < noise1, "Boltzmann T5 resistance anti-monotonicity violated")
        # Independence of kB at fixed (E0, E1, p, B, R)
        temp_alt = _boltzmann_temperature(e0, e1, 3.7 * k_b, p)
        noise1_alt = _johnson_nyquist_noise_sq(3.7 * k_b, temp_alt, bw, r1)
        _require(
            math.isclose(noise1, noise1_alt, rel_tol=TOL, abs_tol=0.0),
            "Boltzmann T4 noise variance unexpectedly depended on kB",
        )


def _fd_partial(fn, p: np.ndarray, axis: int, step: float = 1e-4) -> np.ndarray | float:
    e = np.zeros(4, dtype=float)
    e[axis] = step
    return (
        -fn(p + 2.0 * e) + 8.0 * fn(p + e) - 8.0 * fn(p - e) + fn(p - 2.0 * e)
    ) / (12.0 * step)


def _fd_grad3(phi_fn, p: np.ndarray, step: float = 1e-4) -> np.ndarray:
    return np.array([_fd_partial(phi_fn, p, i + 1, step) for i in range(3)], dtype=float)


def _fd_div3(vec_fn, p: np.ndarray, step: float = 1e-4) -> float:
    return float(sum(_fd_partial(lambda q, idx=i: vec_fn(q)[idx], p, i + 1, step) for i in range(3)))


def _fd_curl3(vec_fn, p: np.ndarray, step: float = 1e-4) -> np.ndarray:
    d1_f2 = float(_fd_partial(lambda q: vec_fn(q)[2], p, 2, step))
    d2_f1 = float(_fd_partial(lambda q: vec_fn(q)[1], p, 3, step))
    d2_f0 = float(_fd_partial(lambda q: vec_fn(q)[0], p, 3, step))
    d0_f2 = float(_fd_partial(lambda q: vec_fn(q)[2], p, 1, step))
    d0_f1 = float(_fd_partial(lambda q: vec_fn(q)[1], p, 1, step))
    d1_f0 = float(_fd_partial(lambda q: vec_fn(q)[0], p, 2, step))
    return np.array([d1_f2 - d2_f1, d2_f0 - d0_f2, d0_f1 - d1_f0], dtype=float)


def _ampere_maxwell_residual(
    curl_b: np.ndarray, j_vec: np.ndarray, dt_e: np.ndarray, eps0: float, mu0: float
) -> np.ndarray:
    return curl_b - (mu0 * j_vec + mu0 * eps0 * dt_e)


def check_charge_continuity_and_maxwell3d() -> None:
    """Cross-check ChargeContinuity.lean (EM1-EM4) and Maxwell3D.lean (PDEs & Euler-Lagrange)."""
    pde_tol = 1e-7

    # EM1 & EM2: 4D two-charge-sector U(1)-conserving Hamiltonian (Q_tot = diag(1, 1, 1, 2) != c*I)
    # commuting with Q_tot = Q_node + Q_b0 + Q_b1 + Q_b2 while [H, Q_node] != 0
    q_node = np.diag([1.0, 0.0, 0.0, 0.0]).astype(complex)
    q_b0 = np.diag([0.0, 1.0, 0.0, 0.0]).astype(complex)
    q_b1 = np.diag([0.0, 0.0, 1.0, 0.0]).astype(complex)
    q_b2 = np.diag([0.0, 0.0, 0.0, 2.0]).astype(complex)
    q_tot = q_node + q_b0 + q_b1 + q_b2
    cross_sector_coupling = 0.0
    h_mat = np.array(
        [
            [0.3, 0.7 - 0.2j, -0.4 + 0.5j, cross_sector_coupling],
            [0.7 + 0.2j, -0.2, 0.6, 0.0],
            [-0.4 - 0.5j, 0.6, 0.1, 0.0],
            [cross_sector_coupling, 0.0, 0.0, 0.5],
        ],
        dtype=complex,
    )
    _require(np.allclose(h_mat, h_mat.conj().T, atol=TOL), "ChargeContinuity H not Hermitian")
    _require(
        not np.allclose(q_tot, q_tot[0, 0] * np.eye(4), atol=1e-6),
        "ChargeContinuity Q_tot must have multiple charge sectors",
    )
    _require(np.allclose(h_mat @ q_tot, q_tot @ h_mat, atol=TOL), "ChargeContinuity [H, Q_tot] != 0")

    psi0 = np.array([0.55 - 0.15j, -0.45 - 0.35j, 0.35 + 0.3j, 0.35 - 0.1j], dtype=complex)
    psi0 /= np.linalg.norm(psi0)

    def ehrenfest_current(x_op: np.ndarray, t_val: float) -> float:
        psi_t = linalg.expm(-1j * t_val * h_mat) @ psi0
        icomm = 1j * (h_mat @ x_op - x_op @ h_mat)
        return float(np.real(np.vdot(psi_t, icomm @ psi_t)))

    t_check = 0.45
    dt = 1e-5
    psi_p = linalg.expm(-1j * (t_check + dt) * h_mat) @ psi0
    psi_m = linalg.expm(-1j * (t_check - dt) * h_mat) @ psi0
    d_qnode_fd = float(np.real(np.vdot(psi_p, q_node @ psi_p) - np.vdot(psi_m, q_node @ psi_m))) / (2.0 * dt)
    i_node = ehrenfest_current(q_node, t_check)
    i_b0 = ehrenfest_current(q_b0, t_check)
    i_b1 = ehrenfest_current(q_b1, t_check)
    i_b2 = ehrenfest_current(q_b2, t_check)
    i_tot = ehrenfest_current(q_tot, t_check)

    _require(abs(i_tot) < TOL, f"EM1 total charge Ehrenfest current nonzero: {i_tot}")
    _require(i_node < -1e-3, f"EM2 node Ehrenfest current must be strictly negative without sign flips: {i_node}")
    _require(math.isclose(i_node, d_qnode_fd, abs_tol=1e-7), "EM1/EM2 Ehrenfest derivative mismatch")
    _require(math.isclose(i_node + i_b0 + i_b1 + i_b2, 0.0, abs_tol=TOL), "EM2 quantum KCL sum != 0")

    # Maxwell3D Witness 2: exact nonzero-transport solution matched to unmodified quantum node current (EM4 / V4)
    eps0 = 1.7
    mu0 = 0.85

    def phi_tr(p: np.ndarray) -> float:
        return float(p[0] * (p[1] ** 2) / 2.0)

    def a_tr(p: np.ndarray) -> np.ndarray:
        return np.zeros(3, dtype=float)

    def rho_tr(p: np.ndarray) -> float:
        return float(-eps0 * p[0])

    def j_tr(p: np.ndarray) -> np.ndarray:
        return np.array([eps0 * p[1], 0.0, 0.0], dtype=float)

    def e_tr(p: np.ndarray) -> np.ndarray:
        return -_fd_grad3(phi_tr, p) - np.asarray(_fd_partial(a_tr, p, 0), dtype=float)

    def b_tr(p: np.ndarray) -> np.ndarray:
        return _fd_curl3(a_tr, p)

    p0 = np.array([t_check, 0.7, -0.3, 1.1], dtype=float)
    dt_rho_tr = float(_fd_partial(rho_tr, p0, 0))
    div_j_tr = _fd_div3(j_tr, p0)
    _require(math.isclose(dt_rho_tr, -eps0, abs_tol=pde_tol), "Maxwell3D transport d_t rho != -eps0")
    _require(math.isclose(div_j_tr, eps0, abs_tol=pde_tol), "Maxwell3D transport div J != eps0")
    _require(math.isclose(dt_rho_tr + div_j_tr, 0.0, abs_tol=pde_tol), "Maxwell3D continuity failed")
    _require(
        math.isclose(_fd_div3(e_tr, p0), rho_tr(p0) / eps0, abs_tol=pde_tol),
        "Maxwell3D transport Gauss electric failed",
    )
    curl_b_tr = _fd_curl3(b_tr, p0)
    dt_e_tr = np.asarray(_fd_partial(e_tr, p0, 0), dtype=float)
    _require(
        np.allclose(_ampere_maxwell_residual(curl_b_tr, j_tr(p0), dt_e_tr, eps0, mu0), np.zeros(3), atol=pde_tol),
        "Maxwell3D transport Ampere-Maxwell failed",
    )

    # Control-volume correspondence (EM4 / V4) directly using unmodified i_node < 0 and positive cell volumes
    vols = np.array([-0.4 * i_node / eps0, -0.6 * i_node / eps0], dtype=float)
    _require(bool(np.all(vols > 0.0)), "Control-volume cells must have positive volume")
    cv_drho = float(np.sum(vols) * dt_rho_tr)
    cv_divj = float(np.sum(vols) * div_j_tr)
    _require(math.isclose(cv_drho, i_node, abs_tol=pde_tol), "Control-volume node current match failed")
    _require(math.isclose(cv_drho + cv_divj, 0.0, abs_tol=pde_tol), "Control-volume balance failed")
    _require(math.isclose(cv_divj, i_b0 + i_b1 + i_b2, abs_tol=pde_tol), "Control-volume KCL correspondence failed")

    # Maxwell3D nontrivial 3D potentials with BOTH nonzero E and nonzero B:
    # verify homogeneous equations (div B = 0, Faraday) and exact off-shell Euler-Lagrange 4-divergence identity
    def phi_nl(p: np.ndarray) -> float:
        t, x, y, z = p
        return float(math.sin(0.8 * t + 0.5 * x) * math.cos(0.4 * y) + 0.3 * z * x)

    def a_nl(p: np.ndarray) -> np.ndarray:
        t, x, y, z = p
        return np.array(
            [
                math.cos(0.6 * t - 0.7 * y) + 0.2 * z * x,
                math.sin(0.5 * t + 0.9 * z) - 0.15 * x * y,
                math.cos(0.4 * x + 0.8 * y) * math.exp(-0.2 * t),
            ],
            dtype=float,
        )

    def e_nl(p: np.ndarray) -> np.ndarray:
        return -_fd_grad3(phi_nl, p) - np.asarray(_fd_partial(a_nl, p, 0), dtype=float)

    def b_nl(p: np.ndarray) -> np.ndarray:
        return _fd_curl3(a_nl, p)

    p_nl = np.array([0.35, -0.45, 0.6, 0.25], dtype=float)
    e_val = e_nl(p_nl)
    b_val = b_nl(p_nl)
    _require(float(np.linalg.norm(e_val)) > 0.1 and float(np.linalg.norm(b_val)) > 0.1, "Nontrivial E/B expected")
    div_b = _fd_div3(b_nl, p_nl)
    _require(abs(div_b) < pde_tol, f"Maxwell3D Gauss magnetic div B != 0: {div_b}")
    curl_e = _fd_curl3(e_nl, p_nl)
    dt_b = np.asarray(_fd_partial(b_nl, p_nl, 0), dtype=float)
    _require(
        np.allclose(curl_e + dt_b, np.zeros(3), atol=pde_tol),
        f"Maxwell3D Faraday law curl E + d_t B != 0: {curl_e + dt_b}",
    )

    # Off-shell Euler-Lagrange first-variation identity for arbitrary smooth sources (rho, J) and variations (dphi, dA)
    def rho_off(p: np.ndarray) -> float:
        return float(0.4 * p[0] - 0.3 * p[1] + 0.2 * p[2])

    def j_off(p: np.ndarray) -> np.ndarray:
        return np.array([0.5 * p[1] + 0.1, -0.3 * p[2] + 0.2, 0.4 * p[0] - 0.1], dtype=float)

    def dphi_fn(p: np.ndarray) -> float:
        return float(math.cos(0.7 * p[0] + 0.3 * p[1] - 0.5 * p[2]) + 0.2 * p[3])

    def da_fn(p: np.ndarray) -> np.ndarray:
        return np.array(
            [
                math.sin(0.5 * p[0] + 0.4 * p[2]),
                math.cos(0.3 * p[1] - 0.6 * p[3]),
                math.sin(0.2 * p[0] - 0.5 * p[1] + 0.3 * p[3]),
            ],
            dtype=float,
        )

    def lagrangian_density(phi_f, a_f, p: np.ndarray) -> float:
        e_f = -_fd_grad3(phi_f, p) - np.asarray(_fd_partial(a_f, p, 0), dtype=float)
        b_f = _fd_curl3(a_f, p)
        return float(
            0.5 * eps0 * np.dot(e_f, e_f)
            - (1.0 / (2.0 * mu0)) * np.dot(b_f, b_f)
            - rho_off(p) * phi_f(p)
            + np.dot(j_off(p), a_f(p))
        )

    tau = 1e-4
    l_plus = lagrangian_density(
        lambda q: phi_nl(q) + tau * dphi_fn(q),
        lambda q: a_nl(q) + tau * da_fn(q),
        p_nl,
    )
    l_minus = lagrangian_density(
        lambda q: phi_nl(q) - tau * dphi_fn(q),
        lambda q: a_nl(q) - tau * da_fn(q),
        p_nl,
    )
    delta_l_gateaux = (l_plus - l_minus) / (2.0 * tau)

    div_e_nl = _fd_div3(e_nl, p_nl)
    dt_e_nl = np.asarray(_fd_partial(e_nl, p_nl, 0), dtype=float)
    curl_b_nl = _fd_curl3(b_nl, p_nl)
    bulk_term = float(
        (eps0 * div_e_nl - rho_off(p_nl)) * dphi_fn(p_nl)
        + np.dot(j_off(p_nl) + eps0 * dt_e_nl - (1.0 / mu0) * curl_b_nl, da_fn(p_nl))
    )

    def lambda_time(q: np.ndarray) -> float:
        return float(-eps0 * np.dot(e_nl(q), da_fn(q)))

    def lambda_space(q: np.ndarray) -> np.ndarray:
        return -eps0 * e_nl(q) * dphi_fn(q) + (1.0 / mu0) * np.cross(b_nl(q), da_fn(q))

    boundary_4div = float(_fd_partial(lambda_time, p_nl, 0)) + _fd_div3(lambda_space, p_nl)
    _require(
        math.isclose(delta_l_gateaux, bulk_term + boundary_4div, abs_tol=1e-6),
        f"Maxwell3D Euler-Lagrange 4-divergence mismatch: {delta_l_gateaux} vs {bulk_term + boundary_4div}",
    )

    # Analytic nonzero-curl magnetostatic solution A=(0, 0, x^2/2) -> B=(0, -x, 0), curl B=(0, 0, -1), J=(0, 0, -1/mu0)
    # exercising the exact same _ampere_maxwell_residual with mu0 != 1 and independent analytic J
    def a_mag(p: np.ndarray) -> np.ndarray:
        return np.array([0.0, 0.0, 0.5 * (p[1] ** 2)], dtype=float)

    curl_b_mag = _fd_curl3(lambda q: _fd_curl3(a_mag, q), p_nl)
    j_mag_analytic = np.array([0.0, 0.0, -1.0 / mu0], dtype=float)
    _require(float(np.linalg.norm(curl_b_mag)) > 0.5, "Nonzero curl B required for permeability check")
    _require(
        np.allclose(
            _ampere_maxwell_residual(curl_b_mag, j_mag_analytic, np.zeros(3), eps0, mu0),
            np.zeros(3),
            atol=pde_tol,
        ),
        "Maxwell3D on-shell Ampere-Maxwell permeability mismatch",
    )


EXACT_VAC_ATT_ASSERT = "math.isclose(added_vac_att, 0.5 * (1.0 - eta), abs_tol=TOL)"


def _single_replace(src: str, target: str, replacement: str, label: str) -> str:
    prod_marker = "\nEXACT_VAC_ATT_ASSERT ="
    idx = src.find(prod_marker)
    if idx < 0:
        raise AssertionError("Missing EXACT_VAC_ATT_ASSERT marker in rosetta_checks.py")
    prod, tail = src[:idx], src[idx:]
    count = prod.count(target)
    if count != 1:
        raise AssertionError(
            f"Expected exact 1 occurrence for {label!r} ({target!r}), found {count}"
        )
    return prod.replace(target, replacement, 1) + tail


def _check_mutations_on_source(src: str) -> None:
    mutations = [
        (
            "double Caves added_out 0.5 prefactor",
            _single_replace(
                src,
                "    return 0.5 * (\n        float(np.sum",
                "    return 1.0 * (\n        float(np.sum",
                "Caves 0.5 prefactor",
            ),
            "check_scattering",
            "Exact vacuum attenuator Caves noise mismatch:",
        ),
        (
            "drop Caves thermal occupation terms",
            _single_replace(
                _single_replace(src, "2.0 * n_th + 1.0", "0.0 * n_th + 1.0", "thermal n_th"),
                "2.0 * m_th + 1.0",
                "0.0 * m_th + 1.0",
                "thermal m_th",
            ),
            "check_scattering",
            "Exact thermal",
        ),
        (
            "mutate exact Caves vacuum-attenuator equality target",
            _single_replace(
                src,
                EXACT_VAC_ATT_ASSERT,
                "math.isclose(added_vac_att, 1.0 * (1.0 - eta), abs_tol=TOL)",
                "exact vacuum attenuator Caves equality check",
            ),
            "check_scattering",
            "Exact vacuum attenuator Caves noise mismatch:",
        ),
        (
            "replace non-orthogonal symplectic inverse with transpose",
            _single_replace(
                src,
                "s_comb_inv = -omega1 @ s_comb.T @ omega1",
                "s_comb_inv = s_comb.T",
                "non-orthogonal symplectic inverse",
            ),
            "check_gaussian",
            "Non-orthogonal symplectic inverse",
        ),
        (
            "flip unitaryToSymplectic -Im block sign",
            _single_replace(
                src,
                "return np.block([[u_mat.real, -u_mat.imag], [u_mat.imag, u_mat.real]])",
                "return np.block([[u_mat.real, u_mat.imag], [u_mat.imag, u_mat.real]])",
                "unitaryToSymplectic -Im sign",
            ),
            "check_gaussian",
            "unitaryToSymplectic M=3",
        ),
        (
            "collapse _embed_modes to identity",
            _single_replace(
                src,
                "        s_out[np.ix_(idx, idx)] = s_sub",
                "        pass",
                "_embed_modes installation",
            ),
            "check_gaussian",
            "MZI transfer matrix mismatch",
        ),
        (
            "reverse 4-mode MZI gate order",
            _single_replace(
                src,
                "    s_mzi_4 = s_bs2_4 @ s_ps1_4 @ s_bs1_4",
                "    s_mzi_4 = s_bs1_4 @ s_ps1_4 @ s_bs2_4",
                "MZI gate composition order",
            ),
            "check_gaussian",
            "MZI transfer matrix mismatch",
        ),
        (
            "corrupt global ModeIdx(E1+E2) environment block permutation",
            _single_replace(
                src,
                "    y_glob = y_blk[:, perm_sum_inv]",
                "    y_glob = y_blk",
                "ModeIdx(E1+E2) column permutation",
            ),
            "check_gaussian",
            "Global ModeIdx(E1+E2) cascade",
        ),
        (
            "drop GaussianBridge G1 off-diagonal cross-covariance",
            _single_replace(
                src,
                "    sigma = np.array([[var_q, cov_qp], [cov_qp, var_p]], dtype=float)",
                "    sigma = np.array([[var_q, 0.0], [0.0, var_p]], dtype=float)",
                "GaussianBridge G1 cross-covariance",
            ),
            "check_gaussian_bridge",
            "Correlated Bridge G1 signed cross-covariance mismatch:",
        ),
        (
            "strip sign from GaussianBridge G1 off-diagonal cross-covariance",
            _single_replace(
                src,
                "    sigma = np.array([[var_q, cov_qp], [cov_qp, var_p]], dtype=float)",
                "    sigma = np.array([[var_q, abs(cov_qp)], [abs(cov_qp), var_p]], dtype=float)",
                "GaussianBridge G1 cross-covariance sign",
            ),
            "check_gaussian_bridge",
            "Neg-correlated Bridge G1 signed cross-covariance mismatch:",
        ),
        (
            "swap GaussianBridge G2 survival and loss coefficients",
            _single_replace(
                src,
                "        sig_out = eta * sig_in + (1.0 - eta) * sig_env",
                "        sig_out = (1.0 - eta) * sig_in + eta * sig_env",
                "GaussianBridge G2 survival/loss swap",
            ),
            "check_gaussian_bridge",
            "Bridge G2 full covariance vs Lindblad survival mismatch:",
        ),
        (
            "freeze p-quadrature variance in GaussianBridge G2 attenuation",
            _single_replace(
                src,
                "        sig_out = eta * sig_in + (1.0 - eta) * sig_env",
                "        sig_out = eta * sig_in + (1.0 - eta) * sig_env; sig_out[1, 1] = sig_in[1, 1]",
                "GaussianBridge G2 p-quadrature attenuation",
            ),
            "check_gaussian_bridge",
            "Bridge G2 full covariance vs Lindblad survival mismatch:",
        ),
        (
            "flip GaussianBridge G3 squeezer quadrature orientation",
            _single_replace(
                src,
                "        sq = np.diag([math.exp(-r), math.exp(r)])",
                "        sq = np.diag([math.exp(r), math.exp(-r)])",
                "GaussianBridge G3 squeezer quadrature sign",
            ),
            "check_gaussian_bridge",
            "Bridge G3 squeezed quadrature orientation mismatch",
        ),
        (
            "flip GaussianBridge transmittance decay sign",
            _single_replace(
                src,
                "        eta = math.exp(-(lam * t_val))",
                "        eta = math.exp(+(lam * t_val))",
                "GaussianBridge eta sign",
            ),
            "check_gaussian_bridge",
            "Bridge G2 survival transmittance out of (0,1]:",
        ),
        (
            "halve Johnson-Nyquist thermal noise prefactor",
            _single_replace(
                src,
                "    s_i = 4.0 * k_b * temp / r_ohm",
                "    s_i = 2.0 * k_b * temp / r_ohm",
                "Johnson-Nyquist 4kBT/R prefactor",
            ),
            "check_boltzmann",
            "Boltzmann T4 Johnson-Nyquist variance mismatch:",
        ),
        (
            "double SI-scale Johnson-Nyquist noise variance only",
            _single_replace(
                src,
                "    return s_i * bw",
                "    return s_i * bw * (2.0 if k_b < 1e-20 else 1.0)",
                "SI-scale Johnson-Nyquist relative tolerance",
            ),
            "check_boltzmann",
            "Boltzmann T4 Johnson-Nyquist variance mismatch:",
        ),
        (
            "inject cross-sector charge-breaking coupling in EM1 Hamiltonian",
            _single_replace(
                src,
                "    cross_sector_coupling = 0.0",
                "    cross_sector_coupling = 0.25",
                "ChargeContinuity cross-sector coupling",
            ),
            "check_charge_continuity_and_maxwell3d",
            "ChargeContinuity [H, Q_tot] != 0",
        ),
        (
            "flip Faraday law sign in Maxwell3D check",
            _single_replace(
                src,
                "        np.allclose(curl_e + dt_b, np.zeros(3), atol=pde_tol),",
                "        np.allclose(curl_e - dt_b, np.zeros(3), atol=pde_tol),",
                "Maxwell3D Faraday sign",
            ),
            "check_charge_continuity_and_maxwell3d",
            "Maxwell3D Faraday law curl E + d_t B != 0:",
        ),
        (
            "double magnetic curl prefactor in Maxwell3D Euler-Lagrange bulk term",
            _single_replace(
                src,
                "        + np.dot(j_off(p_nl) + eps0 * dt_e_nl - (1.0 / mu0) * curl_b_nl, da_fn(p_nl))",
                "        + np.dot(j_off(p_nl) + eps0 * dt_e_nl - (2.0 / mu0) * curl_b_nl, da_fn(p_nl))",
                "Maxwell3D Euler-Lagrange 1/mu0 prefactor",
            ),
            "check_charge_continuity_and_maxwell3d",
            "Maxwell3D Euler-Lagrange 4-divergence mismatch:",
        ),
        (
            "drop mu0 permeability factor in shared Maxwell3D Ampere-Maxwell residual",
            _single_replace(
                src,
                "    return curl_b - (mu0 * j_vec + mu0 * eps0 * dt_e)",
                "    return curl_b - (j_vec + eps0 * dt_e)",
                "Maxwell3D shared Ampere mu0 factor",
            ),
            "check_charge_continuity_and_maxwell3d",
            "Maxwell3D on-shell Ampere-Maxwell permeability mismatch",
        ),
    ]
    for label, mutated, fn_name, expected_diag in mutations:
        ns: dict[str, object] = {}
        try:
            exec(compile(mutated, f"<mutation:{label}>", "exec"), ns)
            ns[fn_name]()  # type: ignore[operator]
        except AssertionError as exc:
            if expected_diag not in str(exc):
                raise AssertionError(
                    f"[NEGATIVE CONTROL WRONG DIAGNOSTIC] {label}: expected {expected_diag!r} in {str(exc)!r}"
                ) from exc
            print(f"PASS (Rosetta negative control rejected): {label}")
        else:
            raise AssertionError(f"[NEGATIVE CONTROL FAILED TO REJECT] {label}")


def verify_negative_controls() -> None:
    """Confirm that Astra-identified physical constant and Hermiticity mutations fail closed."""
    src = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
    _check_mutations_on_source(src)

    # Deleting the exact vacuum-attenuator equality MUST fail _check_mutations_on_source AND CLI immediately
    deleted_src = _single_replace(src, EXACT_VAC_ATT_ASSERT, "True", "delete vac_att equality regression")
    try:
        _check_mutations_on_source(deleted_src)
    except AssertionError as exc:
        if "Expected exact 1 occurrence" not in str(exc):
            raise AssertionError(f"Unexpected error when exact equality deleted: {exc}") from exc
        print("PASS (Rosetta negative control rejected): deleting exact vacuum-attenuator equality breaks gate")
    else:
        raise AssertionError("Deleting exact vacuum-attenuator equality went undetected!")

    if os.environ.get("_ROSETTA_CHILD") != "1":
        child_env = {**os.environ, "_ROSETTA_CHILD": "1"}
        with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False) as tf:
            tf.write(deleted_src)
            deleted_script = pathlib.Path(tf.name)
        try:
            proc = subprocess.run(
                [sys.executable, str(deleted_script), "--verify-negative-controls"],
                text=True,
                capture_output=True,
                check=False,
                env=child_env,
                timeout=30,
            )
            combined = proc.stdout + "\n" + proc.stderr
            if proc.returncode == 0 or "Expected exact 1 occurrence" not in combined:
                raise AssertionError(
                    f"Deleted exact equality script unexpectedly succeeded or gave wrong error:\n{combined}"
                )
            print("PASS (Rosetta CLI negative control rejected): deleted equality CLI exits nonzero")
        finally:
            deleted_script.unlink(missing_ok=True)

        # Typo/truncated CLI flag MUST fail closed (exit != 0) rather than abbreviating or skipping controls.
        typo_proc = subprocess.run(
            [sys.executable, str(pathlib.Path(__file__).resolve()), "--verify-negative-control"],
            text=True,
            capture_output=True,
            check=False,
            env=child_env,
            timeout=30,
        )
        typo_out = typo_proc.stdout + "\n" + typo_proc.stderr
        if typo_proc.returncode == 0 or "unrecognized arguments" not in typo_out:
            raise AssertionError(f"Mistyped CLI flag unexpectedly accepted:\n{typo_out}")
        print("PASS (Rosetta CLI negative control rejected): mistyped CLI flag rejected")

    # Traceless anti-Hermitian perturbation preserves both trace (=1) and Hermitian part,
    # so _assert_density_matrix MUST reject it BEFORE eigvalsh symmetrization.
    rho_clean = np.diag([0.6, 0.4]).astype(complex)
    anti_herm_pert = 1j * np.diag([0.2, -0.2])
    rho_non_herm = rho_clean + anti_herm_pert
    try:
        _assert_density_matrix(rho_non_herm, "anti-Hermitian regression")
    except AssertionError as exc:
        if "Hermiticity failed" not in str(exc):
            raise AssertionError(f"Expected Hermiticity failed, got: {exc}") from exc
        print("PASS (Rosetta negative control rejected): traceless anti-Hermitian perturbation")
    else:
        raise AssertionError("_assert_density_matrix accepted traceless anti-Hermitian perturbation!")


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise RuntimeError("rosetta_checks.py refuses to run with -O / PYTHONOPTIMIZE enabled")
    parser = argparse.ArgumentParser(
        description="QITFoundation Rosetta numerical cross-checks",
        allow_abbrev=False,
    )
    parser.add_argument(
        "--verify-negative-controls",
        action="store_true",
        help="Verify physical mutation and Hermiticity negative controls fail closed.",
    )
    parsed = parser.parse_args(argv)
    check_uncertainty()
    check_lindblad()
    check_gaussian()
    check_scattering()
    check_gaussian_bridge()
    check_boltzmann()
    check_charge_continuity_and_maxwell3d()
    print(
        "Rosetta numerical cross-checks OK "
        "(Uncertainty, Lindblad, Gaussian, Scattering, GaussianBridge, Boltzmann, ChargeContinuity, Maxwell3D)"
    )
    if parsed.verify_negative_controls:
        verify_negative_controls()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
