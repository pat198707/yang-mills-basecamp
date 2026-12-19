import Mathlib
/-! # C4e18: local integrability of the kernel gives all integrability/measurability inputs of C4e16/C4e17

Standalone. Copied unchanged: `C4e13.factorClass` and section C4e14 (shear change of variables). New section C4e18,
for `E : ℝ × ℝ → ℂ` locally integrable (original coordinates `(x0, x1)`):
* `C4e18.integrable_tensor`: `E · (t0 ⊗ t1)` is integrable for factor-class `t0, t1` (integrability part of
  C4e17.hzero_of_tensor's `hT`).
* `C4e18.integrableOn_box_comp_shear`: `E ∘ shear` is integrable on every box `[-R, R] × [A, B]` (C4e16's `hE`).
* `C4e18.aestronglyMeasurable_comp_shear`: `E ∘ shear` is a.e. strongly measurable (C4e16's `hEm`). -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e13
/-- Factor class: smooth, vanishing off some `Icc (-R) R`. Closed under translation. -/
def factorClass : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → f x = 0}
end C4e13

section C4e14part
open MeasureTheory Module

namespace C4e14

/-- The shear `(a, u) ↦ (a - u, a + u)` as a linear map, written by its matrix. -/
noncomputable def shearL : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![1, -1; 1, 1]

lemma shearL_apply (p : ℝ × ℝ) : shearL p = (p.1 - p.2, p.1 + p.2) := by
  rw [shearL, Matrix.toLin_finTwoProd_apply]
  simp only [Prod.mk.injEq]
  constructor <;> ring

lemma det_shearL : LinearMap.det shearL = 2 := by
  rw [shearL, LinearMap.det_toLin, Matrix.det_fin_two_of]
  norm_num

/-- The shear as a measurable equivalence (inverse `(x0, x1) ↦ ((x0 + x1)/2, (x1 - x0)/2)`). -/
noncomputable def shearE : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun q := ((q.1 + q.2) / 2, (q.2 - q.1) / 2)
  left_inv p := by
    ext <;> first | (simp; done) | (simp; ring) | (dsimp only; ring)
  right_inv q := by
    ext <;> first | (simp; done) | (simp; ring) | (dsimp only; ring)
  measurable_toFun :=
    ((continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)).measurable
  measurable_invFun :=
    (((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_snd.sub continuous_fst).div_const 2)).measurable

lemma shearE_apply (p : ℝ × ℝ) : shearE p = (p.1 - p.2, p.1 + p.2) := rfl

lemma coe_shearE : (shearE : ℝ × ℝ → ℝ × ℝ) = shearL := by
  funext p
  rw [shearE_apply, shearL_apply]

/-- Lebesgue measure pushed forward by the shear is half of Lebesgue measure. -/
theorem map_shearE :
    Measure.map shearE (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal |(2 : ℝ)⁻¹| • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ)) (f := shearL)
    (by rw [det_shearL]; norm_num)
  rw [det_shearL] at h
  rw [coe_shearE]
  exact h

/-- Change of variables for the shear: `∫ F(a - u, a + u) d(a,u) = (1/2) • ∫ F`. -/
theorem integral_comp_shear {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : ℝ × ℝ → G) :
    ∫ p : ℝ × ℝ, F (p.1 - p.2, p.1 + p.2) = (1 / 2 : ℝ) • ∫ q : ℝ × ℝ, F q := by
  have h := integral_map_equiv shearE F (μ := (volume : Measure (ℝ × ℝ)))
  rw [map_shearE, integral_smul_measure] at h
  simp only [shearE_apply] at h
  rw [← h, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num

/-- Integrability transfers along the shear. -/
theorem integrable_comp_shear {G : Type*} [NormedAddCommGroup G] {F : ℝ × ℝ → G}
    (hF : Integrable F) : Integrable (fun p : ℝ × ℝ => F (p.1 - p.2, p.1 + p.2)) := by
  have h1 : Integrable F (Measure.map shearE (volume : Measure (ℝ × ℝ))) := by
    rw [map_shearE]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have h2 := (shearE.measurableEmbedding.integrable_map_iff).1 h1
  exact h2

/-- The pairing of `E ∘ shear` with the shear test is half the pairing of `E` with the tensor test. -/
theorem integral_shear_tensor (E : ℝ × ℝ → ℂ) (t0 t1 : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, E (p.1 - p.2, p.1 + p.2) * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ)
      = (1 / 2 : ℝ) • ∫ q : ℝ × ℝ, E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) :=
  integral_comp_shear (fun q : ℝ × ℝ => E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ))

/-- Vanishing on a tensor test gives vanishing on the corresponding shear test. -/
theorem shear_pairing_eq_zero {E : ℝ × ℝ → ℂ} {t0 t1 : ℝ → ℝ}
    (h : ∫ q : ℝ × ℝ, E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) = 0) :
    ∫ p : ℝ × ℝ, E (p.1 - p.2, p.1 + p.2) * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ) = 0 := by
  rw [integral_shear_tensor, h, smul_zero]

end C4e14
end C4e14part

section C4e18part
open MeasureTheory Set
namespace C4e18

theorem integrable_tensor {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) {t0 t1 : ℝ → ℝ}
    (h0 : t0 ∈ C4e13.factorClass) (h1 : t1 ∈ C4e13.factorClass) :
    Integrable (fun q : ℝ × ℝ => E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) := by
  obtain ⟨s0, R0, hR0⟩ := h0
  obtain ⟨s1, R1, hR1⟩ := h1
  have hc : Continuous (fun q : ℝ × ℝ => ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((s0.continuous.comp continuous_fst).mul (s1.continuous.comp continuous_snd))
  have hcs : HasCompactSupport (fun q : ℝ × ℝ => ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) := by
    apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-R0) R0 ×ˢ Icc (-R1) R1))
    intro q hq
    rw [mem_prod, not_and_or] at hq
    rcases hq with h | h
    · simp [hR0 _ h]
    · simp [hR1 _ h]
  have := hE.integrable_smul_right_of_hasCompactSupport hc hcs
  simpa only [smul_eq_mul] using this

theorem integrableOn_box_comp_shear {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (R A B : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => E (p.1 - p.2, p.1 + p.2))
      (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B) := by
  set R' : ℝ := |R| + |A| + |B| with hR'
  set K : Set (ℝ × ℝ) := Icc (-R') R' ×ˢ Icc (-R') R' with hKdef
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hI : Integrable (K.indicator E) :=
    (integrable_indicator_iff hK.measurableSet).2 (hE.integrableOn_isCompact hK)
  have h2 := C4e14.integrable_comp_shear hI
  refine h2.integrableOn.congr_fun ?_
    ((measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Icc.preimage measurable_snd))
  intro p hp
  obtain ⟨⟨h1, h2'⟩, h3, h4⟩ := hp
  have hm : (p.1 - p.2, p.1 + p.2) ∈ K := by
    rw [hKdef, mem_prod, mem_Icc, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [le_abs_self R, neg_abs_le R, le_abs_self A, neg_abs_le A, le_abs_self B, neg_abs_le B,
        abs_nonneg R, abs_nonneg A, abs_nonneg B]
  show K.indicator E (p.1 - p.2, p.1 + p.2) = E (p.1 - p.2, p.1 + p.2)
  rw [indicator_of_mem hm]

theorem aestronglyMeasurable_comp_shear {E : ℝ × ℝ → ℂ} (hEm : AEStronglyMeasurable E volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => E (p.1 - p.2, p.1 + p.2)) volume := by
  have h1 : AEStronglyMeasurable E (Measure.map C4e14.shearE (volume : Measure (ℝ × ℝ))) := by
    rw [C4e14.map_shearE]; exact hEm.smul_measure _
  exact (C4e14.shearE.measurableEmbedding.aestronglyMeasurable_map_iff).1 h1

end C4e18
end C4e18part

#print axioms C4e14.integrable_comp_shear
#print axioms C4e18.integrable_tensor
#print axioms C4e18.integrableOn_box_comp_shear
#print axioms C4e18.aestronglyMeasurable_comp_shear
