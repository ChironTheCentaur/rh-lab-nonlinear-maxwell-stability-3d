/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace NonlinearMaxwellStability3DChallenge

/-- Points of `ℝ³`, as functions `Fin 3 → ℝ`. -/
abbrev R3 := Fin 3 → ℝ
/-- Complex vector fields on `ℝ³`. -/
abbrev VF := R3 → Fin 3 → ℂ
/-- Open cube `Q = (0, π)³`. -/
def cubeQ : Set R3 := Set.pi univ fun _ => Ioo 0 π
/-- Closed cube `Q̄ = [0, π]³`. -/
def cubeQc : Set R3 := Set.pi univ fun _ => Icc 0 π
/-- Interior support cube `K = [a, π - a]³`. -/
def cubeK (a : ℝ) : Set R3 := Set.pi univ fun _ => Icc a (π - a)
/-- Real partial derivative `∂ᵢ f`. -/
def pd (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (Pi.single i 1)
/-- Laplacian `Δ f = ∑ᵢ ∂ᵢ∂ᵢ f`. -/
def lap (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pd i (pd i f) x
/-- Global partial derivative `∂ⱼ F` of a complex scalar field. -/
def pdC (j : Fin 3) (F : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ F x (Pi.single j 1)
/-- Partial derivative within `Q̄` of a complex scalar field. -/
def pdWC (i : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderivWithin ℝ f cubeQc x (Pi.single i 1)
/-- `∇ × E` with derivatives within `Q̄` (for solutions). -/
def curlW (E : VF) (x : R3) : Fin 3 → ℂ :=
  ![pdWC 1 (fun y => E y 2) x - pdWC 2 (fun y => E y 1) x,
    pdWC 2 (fun y => E y 0) x - pdWC 0 (fun y => E y 2) x,
    pdWC 0 (fun y => E y 1) x - pdWC 1 (fun y => E y 0) x]
/-- `∇ × E` with global derivatives (for entire linear Maxwell data). -/
def curlG (E : VF) (x : R3) : Fin 3 → ℂ :=
  ![pdC 1 (fun y => E y 2) x - pdC 2 (fun y => E y 1) x,
    pdC 2 (fun y => E y 0) x - pdC 0 (fun y => E y 2) x,
    pdC 0 (fun y => E y 1) x - pdC 1 (fun y => E y 0) x]
/-- Hermitian squared modulus `|z|² = ∑ᵢ |zᵢ|²`. -/
def nsq (z : Fin 3 → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
/-- Admissible real-valued scalar coefficient class `𝒦(a, M)`: real `q`, `C⁴`, `tsupport q ⊆ K`,
`‖Δ q‖, ‖Δ ∂ⱼ q‖, ‖Δ ∂ᵢ∂ⱼ q‖ ≤ M` in `L²`. (Real-valuedness only; no loss or
energy-conservation condition is imposed or claimed.) -/
def KClass (a M : ℝ) (q : R3 → ℝ) : Prop :=
  ContDiff ℝ 4 q ∧ tsupport q ⊆ cubeK a ∧ ∫ x, (lap q x) ^ 2 ≤ M ^ 2 ∧
    (∀ j, ∫ x, (lap (pd j q) x) ^ 2 ≤ M ^ 2) ∧ ∀ i j, ∫ x, (lap (pd i (pd j q)) x) ^ 2 ≤ M ^ 2
/-- Entire `C⁴` linear time-harmonic Maxwell data satisfying `∇ × ∇ × v = k² v`. -/
def IsMaxData (k : ℝ) (v : VF) : Prop :=
  ContDiff ℝ 4 v ∧ ∀ x, curlG (curlG v) x = ((k ^ 2 : ℝ) : ℂ) • v x
/-- `‖v‖_{C⁴(Q̄)} ≤ ρ`. -/
def C4LeV (v : VF) (ρ : ℝ) : Prop :=
  ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ
/-- PEC-parity Fourier coefficient of component `j` of `w` on `Q = (0, π)³`. -/
def pecCoeff (w : VF) (j : Fin 3) (n : Fin 3 → ℤ) : ℂ :=
  ((1 / π ^ 3 : ℝ) : ℂ) * ∫ x in cubeQ, w x j *
    ∏ i, (((if i = j then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ)
/-- `|n|₁ = ∑ᵢ |nᵢ|`. -/
def n1Norm (n : Fin 3 → ℤ) : ℝ := ∑ i, |((n i : ℤ) : ℝ)|
/-- PEC Wiener norm bound `‖w‖_{W²,𝒫} ≤ r`. -/
def W2PNormLe (w : VF) (r : ℝ) : Prop :=
  (∀ j, Summable (fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖)) ∧
    ∑ j, ∑' n, (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖ ≤ r
/-- Tangential-curl boundary `L²(∂Q)` squared norm `‖ν × (∇ × f)‖²_{L²(∂Q)}`. -/
def tanCurlSq (f : VF) : ℝ :=
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i 0 y) j‖ ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i π y) j‖ ^ 2)
/-- Small `C²(Q̄)` PEC solution of scalar Kerr–Maxwell `∇×∇×u - k² u + q |u|² u = 0`. -/
def IsSmallSolK (q : R3 → ℝ) (k r₀ : ℝ) (v u : VF) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧
    (∀ x ∈ cubeQ,
      curlW (curlW u) x - ((k ^ 2 : ℝ) : ℂ) • u x + ((q x * nsq (u x) : ℝ) : ℂ) • u x = 0) ∧
    (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u x j = v x j) ∧
    W2PNormLe (fun x => u x - v x) r₀
/-- Scalar Kerr–Maxwell `δ`-close tangential-curl data hypothesis: for every admissible incident
field `v` (entire `C⁴`, `∇×∇×v = k² v`, `‖v‖_{C⁴(Q̄)} ≤ ρ₀`) there exist small solutions `u` for `q`
and `u'` for `q'` (each with correction `u - v`, resp. `u' - v`, in the `r₀`-ball of the PEC Wiener
norm `W2PNormLe`) whose measured tangential curls differ by at most `δ` in `L²(∂Q)`. -/
def KDataClose (k ρ₀ r₀ δ : ℝ) (q q' : R3 → ℝ) : Prop :=
  ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolK q k r₀ v u ∧ IsSmallSolK q' k r₀ v u' ∧
    tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2
/-- Real third-order SHG susceptibility tensor field `χ i j l : ℝ³ → ℝ`. -/
abbrev Tens3 := Fin 3 → Fin 3 → Fin 3 → R3 → ℝ
/-- Admissible SHG tensor class: every entry real and in `KClass a M`, and symmetric in `(j, l)`.
For the recovered 2ω tensor `χ` the symmetry loses nothing, since `χ(u₁, u₁)` contracts two copies of
`u₁` and the `(j, l)`-antisymmetric part cancels there. For the ω-channel tensor `χo`, which acts on
the two different arguments `ū₁` and `u₂`, the antisymmetric part could contribute to the equation;
membership of `χo` in this class is an admissibility assumption. -/
def SClass (a M : ℝ) (χ : Tens3) : Prop :=
  (∀ i j l, KClass a M (χ i j l)) ∧ ∀ i j l x, χ i j l x = χ i l j x
/-- Bilinear SHG contraction `χ(A, B)ᵢ = ∑ⱼₗ χᵢⱼₗ(x) Aⱼ Bₗ`. -/
def tAct (χ : Tens3) (x : R3) (A B : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j, ∑ l, ((χ i j l x : ℝ) : ℂ) * A j * B l
/-- Small `C²(Q̄)` PEC solution `(u₁, u₂)` of coupled ω/2ω SHG Maxwell with ω-data `v` and zero 2ω-data. -/
def IsSmallSolS (χ χo : Tens3) (k r₀ : ℝ) (v u₁ u₂ : VF) : Prop :=
  ContDiffOn ℝ 2 u₁ cubeQc ∧ ContDiffOn ℝ 2 u₂ cubeQc ∧
    (∀ x ∈ cubeQ, curlW (curlW u₁) x - ((k ^ 2 : ℝ) : ℂ) • u₁ x =
      (2 : ℂ) • tAct χo x (fun j => (starRingEnd ℂ) (u₁ x j)) (u₂ x)) ∧
    (∀ x ∈ cubeQ, curlW (curlW u₂) x - ((4 * k ^ 2 : ℝ) : ℂ) • u₂ x = tAct χ x (u₁ x) (u₁ x)) ∧
    (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u₁ x j = v x j ∧ u₂ x j = 0) ∧
    W2PNormLe (fun x => u₁ x - v x) r₀ ∧ W2PNormLe u₂ r₀
/-- SHG Maxwell `δ`-close 2ω tangential-curl data hypothesis: for every admissible ω-incident field
`v` (entire `C⁴`, `∇×∇×v = k² v`, `‖v‖_{C⁴(Q̄)} ≤ ρ₀`) there exist small solutions `(u₁, u₂)` for
`(χ, χo)` and `(u₁', u₂')` for `(χ', χo')`, each with correction `u₁ - v` in the `r₀`-ball of the PEC
Wiener norm and, separately, second-harmonic field `u₂` in the `r₀`-ball of the PEC Wiener norm, whose
measured 2ω tangential curls (of `u₂`, `u₂'`) differ by at most `δ` in `L²(∂Q)`. -/
def SDataClose (k ρ₀ r₀ δ : ℝ) (χ χo χ' χo' : Tens3) : Prop :=
  ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u₁ u₂ u₁' u₂' : VF,
    IsSmallSolS χ χo k r₀ v u₁ u₂ ∧ IsSmallSolS χ' χo' k r₀ v u₁' u₂' ∧
      tanCurlSq (fun x => u₂ x - u₂' x) ≤ δ ^ 2
/-- Real fourth-order `χ⁽³⁾` Kerr susceptibility tensor field `χ x i j k l`. -/
abbrev Tens4 := R3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
/-- Symmetry of `χ⁽³⁾` in the two non-conjugated slots: `χᵢⱼₖₗ = χᵢₗₖⱼ`. -/
def TSymm (χ : Tens4) : Prop := ∀ x i j k l, χ x i j k l = χ x i l k j
/-- Admissible `χ⁽³⁾` tensor class: real, `(j, l)`-symmetric, with every entry in `KClass a M`.
(Real-valuedness and slot symmetry only; no loss or energy-conservation condition is imposed.) -/
def TClass (a M : ℝ) (χ : Tens4) : Prop :=
  TSymm χ ∧ ∀ i j k l, KClass a M (fun x => χ x i j k l)
/-- Third-order Kerr polarization `P(E)ᵢ = ∑ⱼₖₗ χᵢⱼₖₗ Eⱼ Ēₖ Eₗ`. -/
def polT (χ : Tens4) (x : R3) (E : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j, ∑ k, ∑ l, (χ x i j k l : ℂ) * E j * (starRingEnd ℂ) (E k) * E l
/-- Small `C²(Q̄)` PEC solution of full `χ⁽³⁾` Kerr–Maxwell `∇×∇×u - k² u + P(u) = 0`. -/
def IsSmallSolT (χ : Tens4) (k r₀ : ℝ) (v u : VF) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧
    (∀ x ∈ cubeQ, curlW (curlW u) x - ((k ^ 2 : ℝ) : ℂ) • u x + polT χ x (u x) = 0) ∧
    (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u x j = v x j) ∧
    W2PNormLe (fun x => u x - v x) r₀
/-- Full `χ⁽³⁾` Kerr–Maxwell `δ`-close tangential-curl data hypothesis: for every admissible incident
field `v` (entire `C⁴`, `∇×∇×v = k² v`, `‖v‖_{C⁴(Q̄)} ≤ ρ₀`) there exist small solutions `u` for `χ`
and `u'` for `χ'` (each with correction `u - v`, resp. `u' - v`, in the `r₀`-ball of the PEC Wiener
norm `W2PNormLe`) whose measured tangential curls differ by at most `δ` in `L²(∂Q)`. -/
def TDataClose (k ρ₀ r₀ δ : ℝ) (χ χ' : Tens4) : Prop :=
  ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolT χ k r₀ v u ∧ IsSmallSolT χ' k r₀ v u' ∧
    tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2

/-- **Theorem 1 (Theorem K — Scalar Kerr–Maxwell `O((log(1/δ))⁻⁴)` Stability):**
`L²(Q)` log stability for real `q(x)` in `∇×∇×E - k² E + q|E|²E = 0`: there exist constants
`C > 0`, `r₁ > 0` and, for `0 < ρ₀, r₀ ≤ r₁`, some `δ₀ ∈ (0, 1)` such that `KDataClose` (for every
admissible incident field, small solutions for both `q` and `q'` with corrections in the `r₀` PEC
Wiener ball and tangential curls `δ`-close in `L²(∂Q)`) implies `‖q - q'‖_{L²(Q)} ≤ C (log(1/δ))⁻⁴`.
The constant `C` is existential; this statement does not fix its value. -/
theorem kerr_scalar_maxwell_log_stability_3d
    {a M k : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → KDataClose k ρ₀ r₀ δ q q' →
          √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ C * Real.log (1 / δ) ^ (-4 : ℝ) := by
  sorry

/-- **Theorem 2 (Scalar Kerr Non-Vacuity):** Distinct `q ≠ q'` with `δ`-close data for every `δ > 0`. -/
theorem kerr_scalar_maxwell_nonvacuous_3d
    {a M k r₁ : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) (hr₁ : 0 < r₁) :
    ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ δ : ℝ, 0 < δ → ∃ q q' : R3 → ℝ, KClass a M q ∧ KClass a M q' ∧ q ≠ q' ∧
        KDataClose k ρ₀ r₀ δ q q' := by
  sorry

/-- **Theorem 3 (Theorem S — Full 27-Entry `χ⁽²⁾` SHG Maxwell `O((log(1/δ))⁻⁴)` Stability):**
`L²(Q)` log stability for the full 27-entry real `(j, l)`-symmetric second-harmonic tensor `χ⁽²⁾` at
`8k²` odd from ω-driven / 2ω-measured tangential-curl data, with an existential constant `C > 0`
(value not fixed by this statement). The hypothesis `SDataClose` requires, for every admissible
ω-incident field, small solutions for both tensor pairs with `u₁ - v` and, separately, `u₂` in the
`r₀` PEC Wiener ball and 2ω tangential curls `δ`-close in `L²(∂Q)`. Input-slot symmetry of the
ω-channel tensors `χo, χo'` is an admissibility assumption; `χo` is not estimated. -/
theorem shg_chi2_tensor_maxwell_log_stability_3d
    {a M k : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ χ χo χ' χo' : Tens3, SClass a M χ → SClass a M χo → SClass a M χ' → SClass a M χo' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → SDataClose k ρ₀ r₀ δ χ χo χ' χo' →
          √(∫ x in cubeQ, ∑ i, ∑ j, ∑ l, (χ i j l x - χ' i j l x) ^ 2) ≤
            C * Real.log (1 / δ) ^ (-4 : ℝ) := by
  sorry

/-- **Theorem 4 (SHG `χ⁽²⁾` Strong Non-Vacuity):** Distinct `χ ≠ χ'` for every `ρ₀, r₀, δ > 0`. -/
theorem shg_chi2_tensor_maxwell_nonvacuous_3d
    {a M k ρ₀ r₀ δ : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    ∃ χ χo χ' χo' : Tens3, SClass a M χ ∧ SClass a M χo ∧ SClass a M χ' ∧ SClass a M χo' ∧
      χ ≠ χ' ∧ SDataClose k ρ₀ r₀ δ χ χo χ' χo' := by
  sorry

/-- **Theorem 5 (Theorem T — Full 81-Entry `χ⁽³⁾` Kerr–Maxwell `O((log(1/δ))⁻⁴)` Stability):**
`L²(Q)` log stability for the full real `(j, l)`-symmetric fourth-order Kerr susceptibility tensor
`χ⁽³⁾` in `∇×∇×E - k² E + P(E) = 0`, with an existential constant `C > 0` (value not fixed by this
statement), under `TDataClose` (for every admissible incident field, small solutions for both `χ`
and `χ'` with corrections in the `r₀` PEC Wiener ball and tangential curls `δ`-close in `L²(∂Q)`). -/
theorem chi3_tensor_maxwell_log_stability_3d
    {a M k : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ χ χ' : Tens4, TClass a M χ → TClass a M χ' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → TDataClose k ρ₀ r₀ δ χ χ' →
          √(∫ x in cubeQ, ∑ i, ∑ j, ∑ s, ∑ l, (χ x i j s l - χ' x i j s l) ^ 2) ≤
            C * Real.log (1 / δ) ^ (-4 : ℝ) := by
  sorry

/-- **Theorem 6 (Full `χ⁽³⁾` Small-Data PEC Well-Posedness):** For small admissible data
(`‖v‖_{C⁴(Q̄)} ≤ ρ₁`) there exists a small `C²(Q̄)` PEC solution `u` with `‖u - v‖_{W²,𝒫} ≤ r₀`, and
it is unique on the closed cube `Q̄` among solutions `u'` whose correction `u' - v` satisfies the same
PEC Wiener bound `‖u' - v‖_{W²,𝒫} ≤ r₀`; no uniqueness outside this class is asserted. -/
theorem chi3_tensor_maxwell_small_data_wellposed_3d
    {a M k : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ r₁ ∧
      ∀ χ : Tens4, TClass a M χ → ∀ v : VF, IsMaxData k v → C4LeV v ρ₁ →
        ∃ u, IsSmallSolT χ k r₀ v u ∧ ∀ u', IsSmallSolT χ k r₀ v u' → EqOn u u' cubeQc := by
  sorry

/-- **Theorem 7 (Full `χ⁽³⁾` Strong Non-Vacuity):** Distinct `χ ≠ χ'` for every `δ > 0`. -/
theorem chi3_tensor_maxwell_nonvacuous_3d
    {a M k r₁ : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) (hr₁ : 0 < r₁) :
    ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ δ : ℝ, 0 < δ → ∃ χ χ' : Tens4, TClass a M χ ∧ TClass a M χ' ∧ χ ≠ χ' ∧
        TDataClose k ρ₀ r₀ δ χ χ' := by
  sorry

end NonlinearMaxwellStability3DChallenge
