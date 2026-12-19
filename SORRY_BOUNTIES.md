# Open statements

There are **no open statements**. `openStatements` in `scripts/AxiomAudit.lean`
is `[]`. The axiom audit rejects any `sorry`, `native_decide`
(`Lean.ofReduceBool`), or project-local `axiom`.

The HSW direct part `Native.channelHolevo_le_classicalCapacity`
(`QITFoundation/R50/Native/Coding/ClassicalCapacity.lean`; Wilde, Theorem 20.3.1,
the `≥` direction, `channelHolevo E ≤ classicalCapacity E hE`) is proved in
that file. The proof bridges
`AxQM.isProductStateAvgAchievableRate_of_lt_channelHolevoChi`
(Nielsen & Chuang, Theorem 12.8) and
`AxQM.Measurement.sum_bornProb_self_le_finrank` to
`Native.IsClassicalAchievableRate`.

The Fock layer (`QITFoundation/R50/Native/Fock/Basic.lean`) is proved. It
contains no `sorry`.
