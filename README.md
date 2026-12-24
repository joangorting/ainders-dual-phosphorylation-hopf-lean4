# Complete Parameter-Rich and Mass-Action Hopf Dichotomy for Three-Intermediate Dual-Phosphorylation Networks (`G1` and `G2`) in Lean 4.36.0

Self-contained, zero-`sorry`, zero-`native_decide`, multi-checker-verified Lean `v4.36.0` / Mathlib `v4.36.0` formalization of four flagship theorems classifying Hopf bifurcations and Hurwitz stability for the two three-intermediate sequential distributive dual-phosphorylation networks $\mathcal{G}_1$ (`KS0, KS1, FS2`) and $\mathcal{G}_2$ (`KS0, KS1, FS1`) of Feliu & Kaihnsa (`arXiv:2405.16179`, up to species relabelling) under both mass-action kinetics and Vassena's parameter-rich / generalized mass-action (GMA) kinetics (`arXiv:2608.27081`).

All four flagship theorems are verified across **three independent kernel implementations** (`lean`, `nanoda_bin`, and `con-ron --verified --jobs=2`), plus a fresh `leanchecker --fresh` replay, local unsandboxed `lake comparator` alignment, and concrete non-vacuity checks in `scripts/Fidelity.lean`.

## Flagship Theorems (`Challenge.lean` / `Solution.lean`)

1. **`HopfCRNT.g2_parameter_rich_no_hopf_and_hurwitz`** (`HopfCRNT/CertG2.lean`):
   For every strictly positive 14-tuple of partial derivatives on $\mathcal{G}_2$, $\Delta_2, \Delta_3, \Delta_4 > 0$ globally (regardless of the sign of $-\det(G_2)$), certified via an exact 2-square integer SOS decomposition of $4\Delta_4(\mathcal{G}_2)$ leaving 172,054 strictly positive monomials. Consequently $\mathcal{G}_2$ admits no nonzero purely imaginary eigenvalues under any parameter-rich kinetics (and in particular under mass-action kinetics) and is strictly Hurwitz-stable whenever $-\det(G_2) > 0$.
2. **`HopfCRNT.g1_parameter_rich_hurwitz_on_positive_det`** (`HopfCRNT/CertG1.lean`):
   For every strictly positive 14-tuple of partial derivatives on $\mathcal{G}_1$, $-\det(G_1) > 0$ implies $\Delta_2, \Delta_3, \Delta_4 > 0$ and strict Hurwitz stability (resolving the 3-intermediate analogue of Vassena's Conjecture 3.1).
3. **`HopfCRNT.g1_mass_action_no_hopf`** (`HopfCRNT/CertG1.lean`):
   At every positive mass-action steady state $(\kappa, x) \in \mathbb{R}_{>0}^{10} \times \mathbb{R}_{>0}^8$ of $\mathcal{G}_1$ (`massActionRHS_G1 κ x = 0`, strictly positive reversible rates), $\Delta_3 > 0$ unconditionally and $G_1$ has no nonzero purely imaginary eigenvalues, formally replacing Feliu & Kaihnsa's 9.4-hour Maple proof in the strictly positive reversible regime.
4. **`HopfCRNT.g1_parameter_rich_hopf_bifurcation_and_gma_realization`** (`HopfCRNT/HopfWitness.lean`):
   Along the explicit 1-parameter positive curve `g1HopfCurve s` ($s > 0$) on $\mathcal{G}_1$, $-\det(G_1) < 0$ everywhere, there is a unique positive root $s^* \in (5000, 10000)$ ($s^* \approx 7105.86$) of $\Delta_4(s) = 0$ with transverse Hurwitz crossing $\Delta_4'(s^*) < 0$, conjugate purely imaginary eigenvalues $\pm i\omega^*$ ($\omega^* \approx 36.52$), strict endpoint spectral separation (`s = 1` has all nonreal eigenvalues in the open LHP; `s = 10000` has an open-RHP nonreal eigenvalue), and an explicit 8-species GMA ODE `gmaRHS_G1 s` vanishing at `unitState = (1, …, 1)`, preserving all 3 conservation laws, whose entrywise partial derivatives (`HasDerivAt`) at `unitState` equal `stoichG1 * rateJacG1 (g1HopfCurve s)`.

## Architecture

- `HopfCRNT/Defs.lean` — Pure textbook definitions (network stoichiometry, conservation laws, reduced $5\times 5$ Jacobians, mass-action & GMA fluxes, Hurwitz determinants, stability predicates).
- `HopfCRNT/RouthHurwitz.lean` — Complete algebraic proofs of degree-5 & degree-4 Schwarz–Lyapunov Routh–Hurwitz theorems, pure-imaginary identities ($\Delta_4 = 0$ and $\Delta_3 \omega^2 = c_5 \Delta_2$), and RHP nonreal root existence.
- `HopfCRNT/KPoly.lean` & `HopfCRNT/PExpr.lean` — Sound, zero-`sorry` Kronecker-packed `Nat` multivariate polynomial arithmetic engine with bit-sliced borrow-free subtraction/inequality (`KPoly.ge`, `KPoly.sub`).
- `HopfCRNT/CharPoly.lean` — Exact unimodular similarity reductions (`shear_reducedJacG1/G2`), expanded characteristic polynomial coefficients, and mass-action steady-state algebraic balance (`massAction_steadyState_G1`).
- `HopfCRNT/CertG1.lean`, `HopfCRNT/CertG2.lean`, `HopfCRNT/HopfWitness.lean` — Complete kernel-checked proofs of Theorems 1–4.
- `Challenge.lean` & `Solution.lean` — Comparator-aligned challenge/solution interface.
- `../scripts/` (shipped alongside `repo/` in the archive) — `verify_all.sh`, `CheckAxioms.lean`, `Fidelity.lean`, `gen_certs.py`, `v0.4.schema.json`, and the separate non-formalized C++ expansion `verify_4int_delta4.cpp` for Proposition 1.

## Reproduction

```bash
cd repo
../scripts/verify_all.sh ../verify_out --clean-build
```

Author: Anders Houlberg (`Ainders Math Lab, Copenhagen, Denmark`, ORCID `0009-0001-5943-3957`). License: MIT.
