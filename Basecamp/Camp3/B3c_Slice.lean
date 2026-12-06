import Mathlib

/-!
# B3c: slice step for tensor tests (camp 3, pure Mathlib)

If `H` is integrable on `E × F` and `∫ (f ⊗ g) • H = 0` for all smooth compactly supported `f`, `g`,
then for each such `g` the partial pairing `x ↦ ∫ g(y) • H(x, y) dy` vanishes almost everywhere.
No density of tensor products is used: Fubini plus Mathlib's
`ae_eq_zero_of_integral_contDiff_smul_eq_zero` in the first factor.
-/

open MeasureTheory
open scoped ContDiff
set_option linter.unusedSectionVars false

namespace B3c

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]

theorem integrable_smul_snd (H : E × F → V) (hH : Integrable H (μ.prod ν))
    (g : F → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun p : E × F => g p.2 • H p) (μ.prod ν) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  exact hH.bdd_smul C ((hg.comp continuous_snd).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => hC p.2)

theorem ae_slice_zero (H : E × F → V) (hH : Integrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0)
    (g : F → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∀ᵐ x ∂μ, ∫ y, g y • H (x, y) ∂ν = 0 := by
  have hHg := integrable_smul_snd H hH g hg.continuous hgc
  have hloc : LocallyIntegrable (fun x => ∫ y, g y • H (x, y) ∂ν) μ :=
    (hHg.integral_prod_left).locallyIntegrable
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  intro f hf hfc
  have hfHg : Integrable (fun p : E × F => f p.1 • (g p.2 • H p)) (μ.prod ν) := by
    obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
    exact hHg.bdd_smul C ((hf.continuous.comp continuous_fst).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => hC p.1)
  calc ∫ x, f x • ∫ y, g y • H (x, y) ∂ν ∂μ
      = ∫ x, ∫ y, f x • (g y • H (x, y)) ∂ν ∂μ := by
        congr 1; ext x; rw [integral_smul]
    _ = ∫ p, f p.1 • (g p.2 • H p) ∂(μ.prod ν) := (integral_prod _ hfHg).symm
    _ = ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) := by
        congr 1; ext p; rw [mul_smul]
    _ = 0 := h f hf hfc g hg hgc

end B3c

#print axioms B3c.ae_slice_zero
