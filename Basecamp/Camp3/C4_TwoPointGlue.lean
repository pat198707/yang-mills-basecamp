import Mathlib
/-! # C4c part 1: countable test families and difference quotients as derivatives (camp 3, pure Mathlib)

Two building blocks for passing from "for every test, for a.e. parameter" to "for a.e. parameter, for every
test in a countable family":
* `C4c1.ae_forall_of_integral_smul_eq_zero`: if each member of a countable family of locally integrable
  functions on a finite-dimensional space integrates to zero against all smooth compactly supported weights,
  then a.e. all members vanish simultaneously.
* `C4c1.hasDerivAt_shiftIntegral`: the shift integral `Φ x = ∫_0^h φ (x + t) dt` of a continuous `φ` has
  derivative `φ (x + h) - φ x`, so a finite difference of a test is the derivative of another test
  (`C4c1.contDiff_shiftIntegral`, `C4c1.shiftIntegral_eq_zero_of_notMem`). -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace C4c1

/-- Countable swap of "for all tests" and "almost everywhere". -/
theorem ae_forall_of_integral_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] {ι : Type*} [Countable ι] {g : ι → E → ℂ}
    (hg : ∀ i, LocallyIntegrable (g i) μ)
    (h : ∀ i, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ p, ψ p • g i p ∂μ = 0) :
    ∀ᵐ p ∂μ, ∀ i, g i p = 0 :=
  ae_all_iff.2 fun i => ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg i) (h i)

/-- The shift integral `∫_0^h φ (x + t) dt`. -/
noncomputable def shiftIntegral (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..h, φ (x + t)

lemma shiftIntegral_eq (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    shiftIntegral h φ x = (∫ u in (0:ℝ)..(x + h), φ u) - ∫ u in (0:ℝ)..x, φ u := by
  unfold shiftIntegral
  rw [intervalIntegral.integral_comp_add_left (fun u => φ u) x, add_zero,
    intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
      (hφ.intervalIntegrable _ _)]

/-- **A finite difference is a derivative.** -/
theorem hasDerivAt_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    HasDerivAt (shiftIntegral h φ) (φ (x + h) - φ x) x := by
  have e : shiftIntegral h φ = fun y => (∫ u in (0:ℝ)..(y + h), φ u) - ∫ u in (0:ℝ)..y, φ u :=
    funext (shiftIntegral_eq h hφ)
  rw [e]
  have h1 : HasDerivAt (fun y => ∫ u in (0:ℝ)..(y + h), φ u) (φ (x + h)) x := by
    have := (hφ.integral_hasStrictDerivAt 0 (x + h)).hasDerivAt
    simpa using this.comp_add_const x h
  exact h1.sub (hφ.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    deriv (shiftIntegral h φ) = fun x => φ (x + h) - φ x :=
  funext fun x => (hasDerivAt_shiftIntegral h hφ x).deriv

/-- The shift integral of a smooth function is smooth. -/
theorem contDiff_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (shiftIntegral h φ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_shiftIntegral h hφ.continuous x).differentiableAt, ?_⟩
  rw [deriv_shiftIntegral h hφ.continuous]
  exact (hφ.comp (contDiff_id.add contDiff_const)).sub hφ

/-- Support of the shift integral: if `φ` vanishes outside `[a, b]` and `0 ≤ h`, the shift integral
vanishes outside `[a - h, b]`. -/
theorem shiftIntegral_eq_zero_of_notMem {h a b : ℝ} (hh : 0 ≤ h) {φ : ℝ → ℝ}
    (hφ : ∀ u, u ∉ Icc a b → φ u = 0) {x : ℝ} (hx : x ∉ Icc (a - h) b) :
    shiftIntegral h φ x = 0 := by
  unfold shiftIntegral
  have hz : ∀ t ∈ uIcc (0:ℝ) h, φ (x + t) = 0 := by
    intro t ht
    rw [uIcc_of_le hh] at ht
    refine hφ _ fun hm => hx ⟨?_, ?_⟩
    · linarith [hm.1, ht.2]
    · linarith [hm.2, ht.1]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) hz]
  simp

end C4c1

#print axioms C4c1.ae_forall_of_integral_smul_eq_zero
#print axioms C4c1.hasDerivAt_shiftIntegral
#print axioms C4c1.contDiff_shiftIntegral
#print axioms C4c1.shiftIntegral_eq_zero_of_notMem
