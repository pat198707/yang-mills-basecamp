import Mathlib

/-!
# C4e9: per-stage integrability for C4e7 (standalone, pure Mathlib)

`C4e7.integral_iteratedDeriv_iterShift_eq_zero` takes, at each stage `k`, the joint integrability of
`z ↦ E z.1 * G z` on `ν.prod (volume.restrict (Ioc 0 h))` with `G (q, t) = ∂^m (I_h^k Φ_{q.1}) (q.2 + t)`.
This file proves the abstract discharge: if `E` is integrable on a measurable set `K`, `G` is
a.e.-strongly measurable, bounded by `C` for `t ∈ s`, and vanishes for `q ∉ K`, `t ∈ s`, and `volume s < ∞`,
then the product is integrable. (For compactly supported tests with support uniform in the parameter,
`K` = parameter set × a compact `u`-interval enlarged by `h`.)
-/

open MeasureTheory Set Filter

namespace C4e9

theorem integrable_mul_of_bound {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {E : Y → ℂ} {G : Y × ℝ → ℝ} {K : Set Y} {s : Set ℝ} {C : ℝ}
    (hK : MeasurableSet K) (hs : MeasurableSet s) (hsf : volume s < ⊤)
    (hE : IntegrableOn E K ν) (hEm : AEStronglyMeasurable E ν)
    (hGm : AEStronglyMeasurable G (ν.prod (volume.restrict s)))
    (hbd : ∀ q, ∀ t ∈ s, |G (q, t)| ≤ C)
    (hsupp : ∀ q, ∀ t ∈ s, q ∉ K → G (q, t) = 0) :
    Integrable (fun z : Y × ℝ => E z.1 * (G z : ℂ)) (ν.prod (volume.restrict s)) := by
  have hEi : Integrable (K.indicator E) ν := hE.integrable_indicator hK
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hsf⟩
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict s) := integrable_const _
  have hdom : Integrable (fun z : Y × ℝ => C * (‖K.indicator E z.1‖ * (1:ℝ)))
      (ν.prod (volume.restrict s)) := by
    first
      | exact (hEi.norm.mul_prod h1).const_mul C
      | exact (Integrable.mul_prod hEi.norm h1).const_mul C
      | exact (MeasureTheory.Integrable.prod_mul hEi.norm h1).const_mul C
  refine hdom.mono' ?_ ?_
  · have hE1 : AEStronglyMeasurable (fun z : Y × ℝ => E z.1) (ν.prod (volume.restrict s)) := by
      first
        | exact hEm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
        | exact hEm.comp_fst
        | exact hEm.prod_mk_left
    exact hE1.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hGm)
  · have hae : ∀ᵐ z ∂(ν.prod (volume.restrict s)), z.2 ∈ s := by
      first
        | exact (Measure.quasiMeasurePreserving_snd).ae (ae_restrict_mem hs)
        | (rw [ae_iff]
           have e : {z : Y × ℝ | ¬ z.2 ∈ s} = univ ×ˢ sᶜ := by ext z; simp
           rw [e, Measure.prod_prod, Measure.restrict_apply hs.compl, compl_inter_self,
             measure_empty, mul_zero])
    filter_upwards [hae] with z hz
    obtain ⟨q, t⟩ := z
    have hz' : t ∈ s := hz
    show ‖E q * ((G (q, t) : ℝ) : ℂ)‖ ≤ C * (‖K.indicator E q‖ * 1)
    by_cases hq : q ∈ K
    · rw [indicator_of_mem hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_one]
      calc ‖E q‖ * |G (q, t)| ≤ ‖E q‖ * C :=
            mul_le_mul_of_nonneg_left (hbd q t hz') (norm_nonneg _)
        _ = C * ‖E q‖ := mul_comm _ _
    · simp [hq, hsupp q t hz' hq]

end C4e9

#print axioms C4e9.integrable_mul_of_bound
