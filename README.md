# 3D Nonlinear Time-Harmonic Maxwell Equations: Logarithmic Stability for Scalar Kerr, Full `χ⁽²⁾` SHG, and Full `χ⁽³⁾` Kerr Tensors (Lean 4.36.0)

Standalone, axiom-clean, 78-module Lean 4.36.0 + Mathlib formalization establishing explicit **`O((log(1/δ))⁻⁴)` `L²(Q)` logarithmic stability estimates** for three nonlinear time-harmonic 3D Maxwell inverse boundary value problems on the perfectly conducting (PEC) cube `Q = (0, π)³` from small-data boundary tangential-curl (`ν × ∇ × E`) `L²(∂Q)` measurements:

1. **Theorem K (`kerr_scalar_maxwell_log_stability_3d`) — Scalar Kerr–Maxwell `q(x) |E|² E`:**
   For `∇ × ∇ × E - k² E + q(x) |E|² E = 0` at any non-resonant `k² ∈ ℤ + 1/2`, proves `‖q - q'‖_{L²(Q)} ≤ C (log(1/δ))⁻⁴` with explicit `C = √(1 + 36 M²)(40π)⁴`, plus strong distinct-pair non-vacuity (`kerr_scalar_maxwell_nonvacuous_3d`).
2. **Theorem S (`shg_chi2_tensor_maxwell_log_stability_3d`) — Full 27-Entry `χ⁽²⁾` Second-Harmonic Generation (SHG) Maxwell:**
   For the coupled `ω/2ω` system `∇×∇×u₁ - k² u₁ = 2 χo(ū₁, u₂)`, `∇×∇×u₂ - 4 k² u₂ = χ(u₁, u₁)` at any `8 k²` odd with `ω`-only excitation and `2ω`-only tangential-curl measurement, proves `‖χ - χ'‖_{L²(Q)} ≤ C (log(1/δ))⁻⁴` in the full 27-entry Frobenius norm with explicit `C = √(27(1 + 36 M²))(16π)⁴`, plus strong distinct-tensor non-vacuity for every `ρ₀, r₀, δ > 0` (`shg_chi2_tensor_maxwell_nonvacuous_3d`).
3. **Theorem T (`chi3_tensor_maxwell_log_stability_3d`) — Full 81-Entry (54-Independent) `χ⁽³⁾` Kerr Tensor Maxwell:**
   For `∇ × ∇ × E - k² E + P_χ(E) = 0` (`P_χ(E)ᵢ = ∑_{j,k,l} χ_{ijkl} E_j Ē_k E_l`, `(j, l)`-symmetric) at any `k² ∈ ℤ + 1/2`, proves `‖χ - χ'‖_{L²(Q)} ≤ C (log(1/δ))⁻⁴` over all 81 entries with explicit `C = 9 √(1 + 36 M²)(50π)⁴` unconditionally via kernel-checked `C₄` block adjugate identities and Bernstein positivity certificates for Lemma `T₂`, plus small-data `C²(Q̄)` PEC well-posedness (`chi3_tensor_maxwell_small_data_wellposed_3d`) and strong distinct-tensor non-vacuity (`chi3_tensor_maxwell_nonvacuous_3d`).

> **Scope notes:** All susceptibility entries are real (lossless), `C⁴`, supported in `[a, π - a]³` with `‖Δ f‖, ‖Δ ∂ⱼ f‖, ‖Δ ∂ᵢ∂ⱼ f‖ ≤ M` in `L²`; `(j, l)`-symmetry is sharp for the recovered `2ω` SHG tensor `χ⁽²⁾` and for `χ⁽³⁾`; in SHG, the `ω`-channel back-reaction tensor `χo` is also placed in the symmetric class `SClass` as a uniform statement restriction (even though `χo(ū₁, u₂)` acts on distinct fields and the stability proof does not use `χo`'s symmetry) and is not estimated; excitations `v` are entire `C⁴` linear Maxwell fields measured in `C⁴(Q̄)` and small solutions require `u - v` (and `u₂` in SHG) in the `r₀`-ball of the weighted PEC-parity Fourier Wiener algebra `W^{2,𝒫}` (`W2PNormLe`); in `Palomar/Challenge.lean`, `C > 0`, `r₁ > 0`, and `0 < δ₀ < 1` are existentially quantified uniformly over the susceptibility classes (with the closed-form `C` expressions above supplied as explicit proof witnesses), and top-level well-posedness is exported for `χ⁽³⁾` (Theorem 6, subsuming scalar Kerr via `kerrT`, while SHG contraction is internal to `SHGForward3D`). Zero `sorry`, zero `native_decide`, strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
