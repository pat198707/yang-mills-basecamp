import Mathlib
/-!
# B3a+: zero extension across the real axis (camp 3, pure Mathlib)

Self-contained: repeats the B3a core verbatim.

Core (`differentiableOn_of_continuousOn_of_off_real`): a function continuous on an open set `U` and
complex-differentiable at every point of `U` off the real axis is complex-differentiable on all of `U`
(Painlevé's theorem for a line). Proof: Morera
(`Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn`) plus Cauchy–Goursat on closed
rectangles (`integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`); rectangles crossing
the axis are cut at `Im = 0`.

New here (`differentiableOn_zero_extension`): if `f` is continuous on `U ∩ {0 ≤ Im}`, vanishes on
`U ∩ ℝ` and is holomorphic above the axis, then `if 0 ≤ Im z then f z else 0` is holomorphic on `U`.
-/
open Complex ComplexConjugate Set intervalIntegral

namespace B3a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The oriented boundary integral of the rectangle with corners `z`, `w`. -/
noncomputable def bdry (f : ℂ → E) (z w : ℂ) : E :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

lemma bdry_eq_zero_of_half {U : Set ℂ} {f : ℂ → E} (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) {z w : ℂ} (hR : Rectangle z w ⊆ U)
    (hs : (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0)) : bdry f z w = 0 := by
  unfold bdry
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w (hc.mono hR)
  intro p hp
  rw [mem_reProdIm] at hp
  have hpR : p ∈ Rectangle z w := by
    rw [Rectangle, mem_reProdIm]
    exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hne : p.im ≠ 0 := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have : 0 ≤ min z.im w.im := le_min ha hb
      exact ne_of_gt (lt_of_le_of_lt this h1)
    · have : max z.im w.im ≤ 0 := max_le ha hb
      exact ne_of_lt (lt_of_lt_of_le h2 this)
  exact (hd p (hR hpR) hne).differentiableWithinAt

lemma continuousOn_vertical {U : Set ℂ} {f : ℂ → E} (hc : ContinuousOn f U) {z w : ℂ}
    (hR : Rectangle z w ⊆ U) {a : ℝ} (ha : a ∈ uIcc z.re w.re) :
    ContinuousOn (fun y : ℝ => f (a + y * I)) (uIcc z.im w.im) := by
  refine hc.comp (by fun_prop : Continuous fun y : ℝ => (a : ℂ) + y * I).continuousOn ?_
  intro y hy
  apply hR
  rw [Rectangle, mem_reProdIm]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  exact ⟨ha, hy⟩

/-- **Painlevé across the real axis.** Continuous on open `U` + holomorphic off `ℝ` ⇒ holomorphic. -/
theorem differentiableOn_of_continuousOn_of_off_real {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E}
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨?_, hc⟩
  intro z w hR
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  change bdry f z w = 0
  by_cases h : (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0)
  · exact bdry_eq_zero_of_half hc hd hR h
  have h0 : (0 : ℝ) ∈ uIcc z.im w.im := by
    rw [mem_uIcc]
    push_neg at h
    rcases le_total 0 z.im with hz | hz
    · exact Or.inr ⟨(h.1 hz).le, hz⟩
    · exact Or.inl ⟨hz, (h.2 hz).le⟩
  have hR1 : Rectangle z ⟨w.re, 0⟩ ⊆ U := by
    intro p hp
    apply hR
    rw [Rectangle, mem_reProdIm] at hp ⊢
    exact ⟨hp.1, uIcc_subset_uIcc left_mem_uIcc h0 hp.2⟩
  have hR2 : Rectangle ⟨z.re, 0⟩ w ⊆ U := by
    intro p hp
    apply hR
    rw [Rectangle, mem_reProdIm] at hp ⊢
    exact ⟨hp.1, uIcc_subset_uIcc h0 right_mem_uIcc hp.2⟩
  have hb1 : bdry f z ⟨w.re, 0⟩ = 0 := by
    apply bdry_eq_zero_of_half hc hd hR1
    rcases le_total 0 z.im with hz | hz
    · exact Or.inl ⟨hz, le_refl _⟩
    · exact Or.inr ⟨hz, le_refl _⟩
  have hb2 : bdry f ⟨z.re, 0⟩ w = 0 := by
    apply bdry_eq_zero_of_half hc hd hR2
    rcases le_total 0 w.im with hw | hw
    · exact Or.inl ⟨le_refl _, hw⟩
    · exact Or.inr ⟨le_refl _, hw⟩
  have hcw := continuousOn_vertical hc hR (right_mem_uIcc (a := z.re) (b := w.re))
  have hcz := continuousOn_vertical hc hR (left_mem_uIcc (a := z.re) (b := w.re))
  have hvw := integral_add_adjacent_intervals
    ((hcw.mono (uIcc_subset_uIcc left_mem_uIcc h0)).intervalIntegrable (μ := MeasureTheory.volume))
    ((hcw.mono (uIcc_subset_uIcc h0 right_mem_uIcc)).intervalIntegrable (μ := MeasureTheory.volume))
  have hvz := integral_add_adjacent_intervals
    ((hcz.mono (uIcc_subset_uIcc left_mem_uIcc h0)).intervalIntegrable (μ := MeasureTheory.volume))
    ((hcz.mono (uIcc_subset_uIcc h0 right_mem_uIcc)).intervalIntegrable (μ := MeasureTheory.volume))
  have hsplit : bdry f z w = bdry f z ⟨w.re, 0⟩ + bdry f ⟨z.re, 0⟩ w := by
    unfold bdry
    dsimp only
    rw [← hvw, ← hvz, smul_add, smul_add]
    abel
  rw [hsplit, hb1, hb2, add_zero]

/-- **Schwarz reflection principle (real axis).** `U` open and symmetric under `conj`; `f`
continuous on `U ∩ {0 ≤ im}`, holomorphic on `U ∩ {0 < im}`, real on `U ∩ ℝ`. Then the
reflected extension is holomorphic on `U`. -/
theorem schwarz_reflection {U : Set ℂ} (hU : IsOpen U) (hsym : ∀ z ∈ U, conj z ∈ U) {f : ℂ → ℂ}
    (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : ∀ z ∈ U, 0 < z.im → DifferentiableAt ℂ f z)
    (hreal : ∀ z ∈ U, z.im = 0 → conj (f z) = f z) :
    DifferentiableOn ℂ (fun z => if 0 ≤ z.im then f z else conj (f (conj z))) U := by
  have hfr : frontier {z : ℂ | 0 ≤ z.im} = {z | z.im = 0} := frontier_setOfPred_le_im 0
  apply differentiableOn_of_continuousOn_of_off_real hU
  · apply ContinuousOn.if
    · intro z hz
      rw [hfr] at hz
      have h1 : conj z = z := conj_eq_iff_im.mpr hz.2
      rw [h1, hreal z hz.1 hz.2]
    · have : closure {z : ℂ | 0 ≤ z.im} = {z | 0 ≤ z.im} :=
        (isClosed_le continuous_const continuous_im).closure_eq
      rw [this]
      exact hc
    · have : closure {z : ℂ | ¬ 0 ≤ z.im} ⊆ {z | z.im ≤ 0} := by
        refine closure_minimal ?_ (isClosed_le continuous_im continuous_const)
        intro z hz
        exact (not_le.mp hz).le
      have hc' : ContinuousOn (fun z => conj (f (conj z))) (U ∩ {z | z.im ≤ 0}) := by
        refine continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn ?_)
        intro z hz
        exact ⟨hsym z hz.1, by simpa using hz.2⟩
      exact hc'.mono (inter_subset_inter_right _ this)
  · intro z hz hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : (fun z : ℂ => if 0 ≤ z.im then f z else conj (f (conj z))) =ᶠ[nhds z]
          (conj ∘ f ∘ conj) := by
        filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds hneg] with p hp
        simp [not_le.mpr (show p.im < 0 from hp)]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have h2 : DifferentiableAt ℂ f (conj z) := hd _ (hsym z hz) (by simpa using hneg)
      simpa using h2.conj_conj
    · have hev : (fun z : ℂ => if 0 ≤ z.im then f z else conj (f (conj z))) =ᶠ[nhds z] f := by
        filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos] with p hp
        simp [(show 0 < p.im from hp).le]
      exact (hd z hz hpos).congr_of_eventuallyEq hev


/-- **B3a+: zero extension across the real axis.** `U` open; `f` continuous on `U ∩ {0 ≤ im}`,
zero on `U ∩ ℝ`, holomorphic on `U ∩ {0 < im}`. Then `f` above / `0` below is holomorphic on `U`. -/
theorem differentiableOn_zero_extension {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E}
    (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : ∀ z ∈ U, 0 < z.im → DifferentiableAt ℂ f z)
    (hzero : ∀ z ∈ U, z.im = 0 → f z = 0) :
    DifferentiableOn ℂ (fun z => if 0 ≤ z.im then f z else 0) U := by
  have hfr : frontier {z : ℂ | 0 ≤ z.im} = {z | z.im = 0} := frontier_setOfPred_le_im 0
  apply differentiableOn_of_continuousOn_of_off_real hU
  · apply ContinuousOn.if
    · intro z hz
      rw [hfr] at hz
      exact hzero z hz.1 hz.2
    · have : closure {z : ℂ | 0 ≤ z.im} = {z | 0 ≤ z.im} :=
        (isClosed_le continuous_const continuous_im).closure_eq
      rw [this]
      exact hc
    · exact continuousOn_const
  · intro z hz hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : (fun z : ℂ => if 0 ≤ z.im then f z else (0 : E)) =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds hneg] with p hp
        simp [not_le.mpr (show p.im < 0 from hp)]
      exact (differentiableAt_const (0 : E)).congr_of_eventuallyEq hev
    · have hev : (fun z : ℂ => if 0 ≤ z.im then f z else (0 : E)) =ᶠ[nhds z] f := by
        filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos] with p hp
        simp [(show 0 < p.im from hp).le]
      exact (hd z hz hpos).congr_of_eventuallyEq hev

end B3a

#print axioms B3a.differentiableOn_of_continuousOn_of_off_real
#print axioms B3a.differentiableOn_zero_extension
