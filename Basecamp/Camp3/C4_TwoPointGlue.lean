import Mathlib
/-! # C4q: dyadic weighted sum turning an L¹-in-parameter bound into a pointwise bound (camp 3, pure Mathlib)

Gap: (A) bounds `∫_s ‖F(w,s)‖` for each fixed `w` (with `δ ≍ Im w`), while C4a6 needs
`‖F(w,s)‖ ≤ K(s) · (Im w)^(-α)` with ONE integrable `K` for all `w`. After the disc sub-mean-value (C4p) one has,
for each dyadic level `j`, a function `k j` with `∫⁻ k j ≤ C · r^j` (`r = 2^(N+1)` up to constants) and
`‖F(w,s)‖ ≤ k j s` whenever `Im w ∈ (2^-(j+1), 2^-j]`. This file proves the measure-theoretic bookkeeping:
`K := ∑' j, t^j * k j` is a.e.-measurable, has finite integral if `t * r < 1`, and dominates `t^j * k j`.
The real-number step `2^(α j) ≤ y^(-α)` for `y ≤ 2^-j` is `rpow_pow_le_rpow_neg`. No holomorphy here. -/

open MeasureTheory
open scoped ENNReal

namespace C4q

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Weighted Tonelli bound. -/
theorem lintegral_weighted_tsum_le (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    (w b : ℕ → ℝ≥0∞) (C : ℝ≥0∞) (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * b j) :
    ∫⁻ s, ∑' j, w j * k j s ∂μ ≤ C * ∑' j, w j * b j := by
  rw [lintegral_tsum (fun j => (hk j).const_mul (w j))]
  calc ∑' j, ∫⁻ s, w j * k j s ∂μ ≤ ∑' j, w j * (C * b j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [lintegral_const_mul'' (w j) (hk j)]
        exact mul_le_mul_right (hint j) (w j)
    _ = C * ∑' j, w j * b j := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        ext j
        ring

/-- The dominating function is a.e.-measurable. -/
theorem aemeasurable_weighted_tsum (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    (t : ℝ≥0∞) : AEMeasurable (fun s => ∑' j, t ^ j * k j s) μ :=
  AEMeasurable.ennreal_tsum fun j => (hk j).const_mul (t ^ j)

/-- Geometric case: finite integral when `t * r < 1`. -/
theorem lintegral_geom_tsum_lt_top (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    {C r t : ℝ≥0∞} (hC : C ≠ ∞) (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * r ^ j) (htr : t * r < 1) :
    ∫⁻ s, ∑' j, t ^ j * k j s ∂μ < ∞ := by
  refine (lintegral_weighted_tsum_le k hk (fun j => t ^ j) (fun j => r ^ j) C hint).trans_lt ?_
  have e : (fun j : ℕ => t ^ j * r ^ j) = fun j => (t * r) ^ j := by
    ext j
    rw [mul_pow]
  show C * ∑' j, t ^ j * r ^ j < ∞
  rw [e, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top hC.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt htr))

/-- Pointwise domination at level `j`. -/
theorem le_weighted_tsum (k : ℕ → S → ℝ≥0∞) (t : ℝ≥0∞) (j : ℕ) (s : S) {g : ℝ≥0∞}
    (hg : g ≤ k j s) : t ^ j * g ≤ ∑' i, t ^ i * k i s :=
  (mul_le_mul_right hg (t ^ j)).trans (ENNReal.le_tsum (f := fun i => t ^ i * k i s) j)

/-- Every `y ∈ (0,1]` lies in a dyadic shell `(2^-(j+1), 2^-j]`. -/
theorem exists_dyadic_index {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) < y ∧ y ≤ (2 : ℝ)⁻¹ ^ j := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_inv₀ hy0).2 hy1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n, ?_, ?_⟩
  · rw [inv_pow]
    exact (inv_lt_comm₀ (by positivity) hy0).2 h2
  · rw [inv_pow]
    exact (le_inv_comm₀ hy0 (by positivity)).2 h1

/-- Real step: on the shell `y ≤ 2^-j`, the weight `(2^α)^j` is at most `y^(-α)`. -/
theorem rpow_pow_le_rpow_neg {y α : ℝ} (j : ℕ) (hy : 0 < y) (hα : 0 ≤ α)
    (h : y ≤ (2 : ℝ)⁻¹ ^ j) : ((2 : ℝ) ^ α) ^ j ≤ y ^ (-α) := by
  have h1 : (2 : ℝ) ^ j ≤ y⁻¹ := by
    rw [inv_pow] at h
    exact (le_inv_comm₀ hy (by positivity)).1 h
  have e : ((2 : ℝ) ^ α) ^ j = ((2 : ℝ) ^ j) ^ α := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ α) j, ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  rw [e, Real.rpow_neg hy.le, ← Real.inv_rpow hy.le]
  exact Real.rpow_le_rpow (by positivity) h1 hα

/-- Assembly (abstract form of the K(s) lemma): if `‖F(w,s)‖ₑ ≤ k j s` whenever `im w` is in the `j`-th dyadic
shell, then `K s := ∑' j, t^j * k j s` satisfies `t^j * ‖F(w,s)‖ₑ ≤ K s` for every `w` with `0 < im w ≤ 1`,
for the shell index `j` of `im w`; and `∫⁻ K < ∞` when `t * r < 1`. -/
theorem dyadic_domination {E : Type*} [NormedAddCommGroup E] (F : ℂ → S → E)
    (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ) {C r t : ℝ≥0∞} (hC : C ≠ ∞)
    (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * r ^ j) (htr : t * r < 1)
    (hshell : ∀ j : ℕ, ∀ w : ℂ, (2 : ℝ)⁻¹ ^ (j + 1) < w.im → w.im ≤ (2 : ℝ)⁻¹ ^ j →
      ∀ s, ‖F w s‖ₑ ≤ k j s) :
    AEMeasurable (fun s => ∑' j, t ^ j * k j s) μ ∧
    ∫⁻ s, ∑' j, t ^ j * k j s ∂μ < ∞ ∧
    ∀ w : ℂ, 0 < w.im → w.im ≤ 1 → ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) < w.im ∧ w.im ≤ (2 : ℝ)⁻¹ ^ j ∧
      ∀ s, t ^ j * ‖F w s‖ₑ ≤ ∑' i, t ^ i * k i s := by
  refine ⟨aemeasurable_weighted_tsum k hk t, lintegral_geom_tsum_lt_top k hk hC hint htr, ?_⟩
  intro w h0 h1
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic_index h0 h1
  exact ⟨j, hj1, hj2, fun s => le_weighted_tsum k t j s (hshell j w hj1 hj2 s)⟩

end C4q

#print axioms C4q.dyadic_domination
#print axioms C4q.rpow_pow_le_rpow_neg
