import Mathlib

/-! # B4: one-variable boundary-value uniqueness under a polynomial growth bound (camp 3, pure Mathlib)

`f` holomorphic on `(A, B) × (0, c)` with `‖f z‖ ≤ K (Im z)^(-N)`, whose boundary pairings
`∫ f(x + iy) φ(x) dx` tend to `0` as `y → 0+` for every smooth compactly supported real `φ` in `(A, B)`,
vanishes identically. Route: an `(N+1)`-fold primitive with a continuous edge value; integration by parts
at fixed height; the limit `y → 0+`; the edge value has vanishing `(N+1)`-st weak derivative, so it is a
polynomial; zero extension across the edge and the identity theorem.

The file contains, in order, the reflection core, the iterated primitive with its edge continuity, the
polynomial lemma for weak derivatives, the integration-by-parts and edge-limit steps, and the assembly. -/

section PartReflection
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
end PartReflection

section PartPrimitive
section B3bpart
/-! B3b: primitives on rectangles (more generally on open sets of the form
`s ×ℂ t` with `s`, `t` order-connected), pure Mathlib. Mathlib (HasPrimitives.lean) has this only for
balls (`IsConservativeOn.isExactOn_ball`) and for `univ`. Proof: the wedge integral from a fixed base
point `p` is additive along `U` (copy of `IsConservativeOn.eventually_nhds_wedgeIntegral_sub_wedgeIntegral`
with the ball replaced by `s ×ℂ t`), and locally equals `const + wedgeIntegral z · f`, whose
derivative at `z` is Mathlib's ball lemma `IsConservativeOn.hasDerivAt_wedgeIntegral`. -/
open Complex Set Metric Filter Topology

namespace B3b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {s t : Set ℝ} {f : ℂ → E}

lemma mem_aux {x y : ℝ} : (x : ℂ) + y * I ∈ s ×ℂ t ↔ x ∈ s ∧ y ∈ t := by
  simp [mem_reProdIm]

/-- Additivity of the wedge integral inside `s ×ℂ t` (any base point `p` of the set). -/
lemma wedgeIntegral_sub_wedgeIntegral (hs : s.OrdConnected) (ht : t.OrdConnected)
    (f_cont : ContinuousOn f (s ×ℂ t)) (hf : IsConservativeOn f (s ×ℂ t))
    {p z w : ℂ} (hp : p ∈ s ×ℂ t) (hz : z ∈ s ×ℂ t) (hw : w ∈ s ×ℂ t) :
    wedgeIntegral p w f - wedgeIntegral p z f = wedgeIntegral z w f := by
  rw [mem_reProdIm] at hp hz hw
  set I₁ :=     ∫ x in p.re..w.re, f (x + p.im * I)
  set I₂ := I • ∫ y in p.im..w.im, f (w.re + y * I)
  set I₃ :=     ∫ x in p.re..z.re, f (x + p.im * I)
  set I₄ := I • ∫ y in p.im..z.im, f (z.re + y * I)
  set I₅ :=     ∫ x in z.re..w.re, f (x + z.im * I)
  set I₆ := I • ∫ y in z.im..w.im, f (w.re + y * I)
  set I₇ :=     ∫ x in z.re..w.re, f (x + p.im * I)
  set I₈ := I • ∫ y in p.im..z.im, f (w.re + y * I)
  have integrableHoriz (a₁ a₂ b : ℝ) (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (hb : b ∈ t) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + b * I)) MeasureTheory.volume a₁ a₂ := by
    apply ContinuousOn.intervalIntegrable
    refine f_cont.comp (by fun_prop) ?_
    intro x hx
    exact mem_aux.2 ⟨hs.uIcc_subset ha₁ ha₂ hx, hb⟩
  have integrableVert (a b₁ b₂ : ℝ) (ha : a ∈ s) (hb₁ : b₁ ∈ t) (hb₂ : b₂ ∈ t) :
      IntervalIntegrable (fun y : ℝ ↦ f (a + y * I)) MeasureTheory.volume b₁ b₂ := by
    apply ContinuousOn.intervalIntegrable
    refine f_cont.comp (by fun_prop) ?_
    intro y hy
    exact mem_aux.2 ⟨ha, ht.uIcc_subset hb₁ hb₂ hy⟩
  have hI₁ : I₁ = I₃ + I₇ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (integrableHoriz _ _ _ hp.1 hz.1 hp.2) (integrableHoriz _ _ _ hz.1 hw.1 hp.2)]
  have hI₂ : I₂ = I₈ + I₆ := by
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (integrableVert _ _ _ hw.1 hp.2 hz.2) (integrableVert _ _ _ hw.1 hz.2 hw.2)]
  have hI₀ : I₇ - I₅ + I₈ - I₄ = 0 := by
    have hU : Rectangle (z.re + p.im * I) (w.re + z.im * I) ⊆ s ×ℂ t := by
      intro q hq
      simp only [Rectangle, mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] at hq
      rw [mem_reProdIm]
      exact ⟨hs.uIcc_subset hz.1 hw.1 hq.1, ht.uIcc_subset hp.2 hz.2 hq.2⟩
    simpa [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] using
      hf (z.re + p.im * I) (w.re + z.im * I) hU
  grind [wedgeIntegral]

/-- **Morera on rectangles**: on an open `s ×ℂ t` (`s`, `t` order-connected, e.g. an open rectangle
`Ioo a b ×ℂ Ioo c d`), the wedge integral from any base point is a primitive. -/
theorem hasDerivAt_wedgeIntegral (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hU : IsOpen (s ×ℂ t)) (f_cont : ContinuousOn f (s ×ℂ t)) (hf : IsConservativeOn f (s ×ℂ t))
    {p z : ℂ} (hp : p ∈ s ×ℂ t) (hz : z ∈ s ×ℂ t) [CompleteSpace E] :
    HasDerivAt (fun w ↦ wedgeIntegral p w f) (f z) z := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  have hloc : HasDerivAt (fun w ↦ wedgeIntegral z w f) (f z) z :=
    (hf.mono hball).hasDerivAt_wedgeIntegral (f_cont.mono hball) (mem_ball_self hρ)
  refine (hloc.const_add (wedgeIntegral p z f)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [← wedgeIntegral_sub_wedgeIntegral hs ht f_cont hf hp hz hw]
  abel

theorem isExactOn_of_isConservativeOn [CompleteSpace E] (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hU : IsOpen (s ×ℂ t)) (f_cont : ContinuousOn f (s ×ℂ t)) (hf : IsConservativeOn f (s ×ℂ t)) :
    IsExactOn f (s ×ℂ t) := by
  by_cases hne : (s ×ℂ t).Nonempty
  · obtain ⟨p, hp⟩ := hne
    exact ⟨fun w ↦ wedgeIntegral p w f,
      fun z hz ↦ hasDerivAt_wedgeIntegral hs ht hU f_cont hf hp hz⟩
  · exact ⟨0, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩

/-- A holomorphic function on an open `s ×ℂ t` (e.g. an open rectangle) has a primitive. -/
theorem _root_.DifferentiableOn.isExactOn_reProdIm [CompleteSpace E] (hs : s.OrdConnected)
    (ht : t.OrdConnected) (hU : IsOpen (s ×ℂ t)) (hf : DifferentiableOn ℂ f (s ×ℂ t)) :
    IsExactOn f (s ×ℂ t) :=
  isExactOn_of_isConservativeOn hs ht hU hf.continuousOn hf.isConservativeOn

/-- Open rectangle form. -/
theorem _root_.DifferentiableOn.isExactOn_rect [CompleteSpace E] {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d)) : IsExactOn f (Ioo a b ×ℂ Ioo c d) :=
  hf.isExactOn_reProdIm ordConnected_Ioo ordConnected_Ioo (isOpen_Ioo.reProdIm isOpen_Ioo)

/-- Iterated primitives (what Q8's S3 uses): a chain `G 0 = f`, `(G (k+1))' = G k` on `U`. -/
theorem exists_iterated_primitive [CompleteSpace E] (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hU : IsOpen (s ×ℂ t)) (hf : DifferentiableOn ℂ f (s ×ℂ t)) :
    ∃ G : ℕ → ℂ → E, G 0 = f ∧ ∀ k, DifferentiableOn ℂ (G k) (s ×ℂ t) ∧
      ∀ z ∈ s ×ℂ t, HasDerivAt (G (k + 1)) (G k z) z := by
  have step : ∀ g : ℂ → E, DifferentiableOn ℂ g (s ×ℂ t) →
      ∃ h : ℂ → E, DifferentiableOn ℂ h (s ×ℂ t) ∧ ∀ z ∈ s ×ℂ t, HasDerivAt h (g z) z := by
    intro g hg
    obtain ⟨h, hh⟩ := hg.isExactOn_reProdIm hs ht hU
    exact ⟨h, fun z hz ↦ (hh z hz).differentiableAt.differentiableWithinAt, hh⟩
  choose F hF using step
  let S : {g : ℂ → E // DifferentiableOn ℂ g (s ×ℂ t)} → {g : ℂ → E // DifferentiableOn ℂ g (s ×ℂ t)} :=
    fun g ↦ ⟨F g.1 g.2, (hF g.1 g.2).1⟩
  refine ⟨fun k ↦ (S^[k] ⟨f, hf⟩).1, rfl, fun k ↦ ⟨(S^[k] ⟨f, hf⟩).2, fun z hz ↦ ?_⟩⟩
  simp only [Function.iterate_succ_apply']
  exact (hF _ _).2 z hz

end B3b

end B3bpart

/-! B3b+ step lemma, part 1. Pure Mathlib.
Vertical FTC for a primitive on the rectangle `Ioo A B ×ℂ Ioo 0 c`, the `y^(-α)` bound on the vertical
integral, the explicit rpow integral bounds for α > 1 and α < 1, and integrability of the vertical slice
down to `Im = 0` when α < 1 (the source of continuity up to the edge). Uniformity in `x` NOT here yet. -/
open Complex Set MeasureTheory intervalIntegral

namespace B3bplus

lemma mem_rect {A B c x t : ℝ} (hx : x ∈ Ioo A B) (ht : t ∈ Ioo 0 c) :
    (x : ℂ) + t * I ∈ Ioo A B ×ℂ Ioo 0 c := by
  rw [mem_reProdIm]; simpa using And.intro hx ht

/-- Vertical FTC: `G(x+iy) = G(x+ic') - i ∫_y^{c'} g(x+it) dt` for a primitive `G` of `g`. -/
theorem vertical_ftc {A B c x y c' : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hx : x ∈ Ioo A B) (hy : y ∈ Ioo 0 c) (hc' : c' ∈ Ioo 0 c) :
    G (x + y * I) = G (x + c' * I) - I * ∫ t in y..c', g (x + t * I) := by
  have hsub : uIcc y c' ⊆ Ioo 0 c := ordConnected_Ioo.uIcc_subset hy hc'
  have hderiv : ∀ t ∈ uIcc y c',
      HasDerivAt (fun s : ℝ => G (x + s * I)) (g (x + t * I) * I) t := by
    intro t ht
    have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ)
    have h2 := (hG _ (mem_rect hx (hsub ht))).comp (t : ℂ) h1
    exact h2.comp_ofReal
  have hint : IntervalIntegrable (fun t : ℝ => g (x + t * I) * I) volume y c' := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub ht))
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_mul_const] at key
  linear_combination key

/-- The vertical integral is bounded by `K ∫_y^{c'} t^(-α)`. -/
theorem norm_vertical_integral_le {x y c' α K : ℝ} {g : ℂ → ℂ} (hy0 : 0 < y) (hyc : y ≤ c')
    (hb : ∀ t ∈ Icc y c', ‖g (x + t * I)‖ ≤ K * t ^ (-α)) :
    ‖∫ t in y..c', g (x + t * I)‖ ≤ K * ∫ t in y..c', t ^ (-α) := by
  rw [← intervalIntegral.integral_const_mul]
  refine norm_integral_le_of_norm_le hyc (Filter.Eventually.of_forall fun t ht => ?_) ?_
  · exact hb t ⟨le_of_lt ht.1, ht.2⟩
  · apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_rpow
    right
    intro h0
    rw [uIcc_of_le hyc] at h0
    exact absurd h0.1 (not_le.mpr hy0)

/-- α > 1: `∫_y^{c'} t^(-α) ≤ y^(1-α)/(α-1)` (the exponent drops by one). -/
theorem integral_rpow_le_of_one_lt {y c' α : ℝ} (hy0 : 0 < y) (hyc : y ≤ c') (hα : 1 < α) :
    ∫ t in y..c', t ^ (-α) ≤ y ^ (1 - α) / (α - 1) := by
  have h0 : (0 : ℝ) ∉ uIcc y c' := by
    rw [uIcc_of_le hyc]; intro h; exact absurd h.1 (not_le.mpr hy0)
  rw [integral_rpow (Or.inr ⟨ne_of_lt (by linarith), h0⟩)]
  have hc0 : 0 < c' := lt_of_lt_of_le hy0 hyc
  have e1 : -α + 1 = -(α - 1) := by ring
  have e2 : 1 - α = -(α - 1) := by ring
  rw [e1, e2]
  have hpos : 0 ≤ c' ^ (-(α - 1)) := Real.rpow_nonneg hc0.le _
  have hd : 0 < α - 1 := by linarith
  rw [div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- α < 1: `∫_y^{c'} t^(-α) ≤ c'^(1-α)/(1-α)` uniformly in `y > 0`. -/
theorem integral_rpow_le_of_lt_one {y c' α : ℝ} (hy0 : 0 < y) (hyc : y ≤ c') (hα : α < 1) :
    ∫ t in y..c', t ^ (-α) ≤ c' ^ (1 - α) / (1 - α) := by
  have h0 : (0 : ℝ) ∉ uIcc y c' := by
    rw [uIcc_of_le hyc]; intro h; exact absurd h.1 (not_le.mpr hy0)
  rw [integral_rpow (Or.inl (by linarith))]
  have e1 : -α + 1 = 1 - α := by ring
  rw [e1]
  have hd : 0 < 1 - α := by linarith
  have hy : 0 ≤ y ^ (1 - α) := Real.rpow_nonneg hy0.le _
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- α < 1: the vertical slice is integrable on `(0, c')`, so `y ↦ ∫_y^{c'}` extends to `y = 0`. -/
theorem integrableOn_slice {A B c x c' α K : ℝ} {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c)) (hx : x ∈ Ioo A B) (hc' : c' ∈ Ioo 0 c)
    (hα : α < 1) (hb : ∀ t ∈ Ioo 0 c', ‖g (x + t * I)‖ ≤ K * t ^ (-α)) :
    IntegrableOn (fun t : ℝ => g (x + t * I)) (Ioo 0 c') := by
  have hsub : Ioo 0 c' ⊆ Ioo 0 c := Ioo_subset_Ioo_right hc'.2.le
  have hmeas : AEStronglyMeasurable (fun t : ℝ => g (x + t * I)) (volume.restrict (Ioo 0 c')) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub ht))
  have hdom : IntegrableOn (fun t : ℝ => K * t ^ (-α)) (Ioo 0 c') :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hc'.1).2 (by linarith)).const_mul K
  refine hdom.mono' hmeas ?_
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hb)

/-- **Step lemma, α > 1**: a primitive of a `y^(-α)`-bounded function is `y^(-(α-1))`-bounded,
uniformly on `Icc A' B' × (0, c']` (A < A', B' < B, c' < c). -/
theorem step_bound {A B c A' B' c' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∃ K', 0 ≤ K' ∧ ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c', ‖G (x + y * I)‖ ≤ K' * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (fun x : ℝ => G (x + c' * I)) (Icc A' B') := by
    intro x hx
    have := (hG _ (mem_rect (hxR x hx) hc')).continuousAt
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := G) (f := fun x : ℝ => (x : ℂ) + c' * I) this (by fun_prop))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hd : 0 < α - 1 := by linarith
  refine ⟨C' * c' ^ (α - 1) + K / (α - 1),
    add_nonneg (mul_nonneg hC'0 (Real.rpow_nonneg hc'.1.le _)) (div_nonneg hK hd.le), fun x hx y hy => ?_⟩
  have hy' : y ∈ Ioo 0 c := ⟨hy.1, lt_of_le_of_lt hy.2 hc'.2⟩
  set P := y ^ (-(α - 1)) with hPdef
  have hP1 : 1 ≤ c' ^ (α - 1) * P := by
    have h1 : c' ^ (-(α - 1)) ≤ P := Real.rpow_le_rpow_of_nonpos hy.1 hy.2 (by linarith)
    have h2 : c' ^ (α - 1) * c' ^ (-(α - 1)) = 1 := by
      rw [Real.rpow_neg hc'.1.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc'.1 _).ne']
    calc (1 : ℝ) = c' ^ (α - 1) * c' ^ (-(α - 1)) := h2.symm
      _ ≤ c' ^ (α - 1) * P := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc'.1.le _)
  have hftc := vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * ∫ t in y..c', t ^ (-α) := by
    apply norm_vertical_integral_le hy.1 hy.2
    intro t ht
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hc'.2⟩
    simpa using hb _ (mem_rect (hxR x hx) ht')
  have hrp : ∫ t in y..c', t ^ (-α) ≤ P / (α - 1) := by
    have := integral_rpow_le_of_one_lt hy.1 hy.2 hα
    rwa [show (1 : ℝ) - α = -(α - 1) by ring] at this
  have hGc : ‖G (x + c' * I)‖ ≤ C' := (hC x hx).trans (le_max_left _ _)
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ C' + K * (P / (α - 1)) := add_le_add hGc (hint.trans (mul_le_mul_of_nonneg_left hrp hK))
    _ ≤ C' * (c' ^ (α - 1) * P) + K * (P / (α - 1)) := by
        gcongr; exact le_mul_of_one_le_right hC'0 hP1
    _ = (C' * c' ^ (α - 1) + K / (α - 1)) * P := by ring

/-! ### Part 2: edge continuity for α < 1. -/

lemma rect_open {A B c : ℝ} : IsOpen (Ioo A B ×ℂ Ioo 0 c) := isOpen_Ioo.reProdIm isOpen_Ioo

/-- α < 1: `‖∫_0^y g(x+it)‖ ≤ K·y^(1-α)/(1-α)` (lower limit 0 allowed). -/
theorem norm_slice_integral_le {A B c x y c' α K : ℝ} {g : ℂ → ℂ}
    (hx : x ∈ Ioo A B) (hy : y ∈ Icc 0 c') (hc' : c' ∈ Ioo 0 c) (hα : α < 1)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ‖∫ t in (0:ℝ)..y, g (x + t * I)‖ ≤ K * (y ^ (1 - α) / (1 - α)) := by
  have hle : ‖∫ t in (0:ℝ)..y, g (x + t * I)‖ ≤ ∫ t in (0:ℝ)..y, K * t ^ (-α) := by
    refine norm_integral_le_of_norm_le hy.1 (Filter.Eventually.of_forall fun t ht => ?_) ?_
    · have ht' : t ∈ Ioo 0 c := ⟨ht.1, lt_of_le_of_lt (ht.2.trans hy.2) hc'.2⟩
      simpa using hb _ (mem_rect hx ht')
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))] at hle
  have e1 : -α + 1 = 1 - α := by ring
  rw [e1, Real.zero_rpow (by linarith : (1 - α) ≠ 0), sub_zero] at hle
  exact hle

/-- α < 1: `x ↦ ∫_0^{c'} g(x+it)` is continuous on `(A,B)` (dominated convergence, bound `K t^(-α)`). -/
theorem continuousAt_edge_integral {A B c x₀ c' α K : ℝ} {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c)) (hx₀ : x₀ ∈ Ioo A B) (hc' : c' ∈ Ioo 0 c)
    (hα : α < 1) (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ContinuousAt (fun x : ℝ => ∫ t in (0:ℝ)..c', g (x + t * I)) x₀ := by
  have hev : ∀ᶠ x in nhds x₀, x ∈ Ioo A B := Ioo_mem_nhds hx₀.1 hx₀.2
  have hI : uIoc (0:ℝ) c' = Ioc 0 c' := uIoc_of_le hc'.1.le
  have hsub : ∀ t ∈ Ioc (0:ℝ) c', t ∈ Ioo 0 c := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hc'.2⟩
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun (x : ℝ) (t : ℝ) => g (x + t * I)) (bound := fun t => K * t ^ (-α)) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with x hx
    rw [hI]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub t ht))
  · filter_upwards [hev] with x hx
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [hI] at ht
    simpa using hb _ (mem_rect hx (hsub t ht))
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
  · refine Filter.Eventually.of_forall fun t ht => ?_
    rw [hI] at ht
    have hm := mem_rect hx₀ (hsub t ht)
    have hgat : ContinuousAt g ((x₀ : ℂ) + t * I) := hgc.continuousAt (rect_open.mem_nhds hm)
    exact ContinuousAt.comp (g := g) (f := fun x : ℝ => (x : ℂ) + t * I) hgat (by fun_prop)

/-- **Edge continuity, α < 1.** With `F = G` above the edge and
`F(x) = G(x+ic') - i∫_0^{c'} g(x+it)` on it, `F` is continuous on `Ioo A B ×ℂ Ico 0 c'`. -/
theorem edge_continuousOn {A B c c' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c)) (hc' : c' ∈ Ioo 0 c) (hα : α < 1)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ContinuousOn (fun z : ℂ => if 0 < z.im then G z
      else G (z.re + c' * I) - I * ∫ t in (0:ℝ)..c', g (z.re + t * I)) (Ioo A B ×ℂ Ico 0 c') := by
  set F : ℂ → ℂ := fun z => if 0 < z.im then G z
      else G (z.re + c' * I) - I * ∫ t in (0:ℝ)..c', g (z.re + t * I) with hFdef
  set Φ : ℝ → ℂ := fun x => G (x + c' * I) - I * ∫ t in (0:ℝ)..c', g (x + t * I) with hΦdef
  set J : ℂ → ℂ := fun z => ∫ t in (0:ℝ)..z.im, g (z.re + t * I) with hJdef
  have hc'c : Ioo (0:ℝ) c' ⊆ Ioo 0 c := Ioo_subset_Ioo_right hc'.2.le
  -- slice interval-integrability on [0, c']
  have hII : ∀ x ∈ Ioo A B, IntervalIntegrable (fun t : ℝ => g (x + t * I)) volume 0 c' := by
    intro x hx
    have hio := integrableOn_slice hgc hx hc' hα (fun t ht => by
      simpa using hb _ (mem_rect hx (hc'c ht)))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hc'.1.le).2 hio
  have rep : ∀ z ∈ Ioo A B ×ℂ Ico 0 c', F z = Φ z.re + I * J z := by
    intro z hz
    rw [mem_reProdIm] at hz
    by_cases h : 0 < z.im
    · have hy : z.im ∈ Ioo 0 c := ⟨h, lt_of_lt_of_le hz.2.2 hc'.2.le⟩
      have hftc := vertical_ftc hG hgc hz.1 hy hc'
      rw [re_add_im] at hftc
      have h1 : IntervalIntegrable (fun t : ℝ => g (z.re + t * I)) volume 0 z.im :=
        (hII _ hz.1).mono_set (by
        rw [uIcc_of_le h.le, uIcc_of_le hc'.1.le]; exact Icc_subset_Icc_right hz.2.2.le)
      have h2 : IntervalIntegrable (fun t : ℝ => g (z.re + t * I)) volume z.im c' :=
        (hII _ hz.1).mono_set (by
        rw [uIcc_of_le hz.2.2.le, uIcc_of_le hc'.1.le]; exact Icc_subset_Icc_left h.le)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      simp only [hFdef, hΦdef, hJdef, if_pos h]
      rw [hftc, ← hadd]; ring
    · have h0 : z.im = 0 := le_antisymm (not_lt.mp h) hz.2.1
      have hF : F z = Φ z.re := by simp only [hFdef, hΦdef]; exact if_neg h
      rw [hF]
      simp only [hJdef, h0, intervalIntegral.integral_same, mul_zero, add_zero]
  intro z₀ hz₀
  have hz₀' := hz₀
  rw [mem_reProdIm] at hz₀'
  by_cases h : 0 < z₀.im
  · have hmem : z₀ ∈ Ioo A B ×ℂ Ioo 0 c := by
      rw [mem_reProdIm]; exact ⟨hz₀'.1, h, lt_of_lt_of_le hz₀'.2.2 hc'.2.le⟩
    have hGc : ContinuousAt G z₀ := (hG z₀ hmem).continuousAt
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    have heq : G =ᶠ[nhds z₀] F := by
      filter_upwards [hopen.mem_nhds h] with z hz
      simp only [hFdef, if_pos (show 0 < z.im from hz)]
    exact (hGc.congr heq).continuousWithinAt
  · have h0 : z₀.im = 0 := le_antisymm (not_lt.mp h) hz₀'.2.1
    -- Φ continuous at z₀.re
    have hΦ : ContinuousAt Φ z₀.re := by
      have hGc' : ContinuousAt (fun x : ℝ => G (x + c' * I)) z₀.re := by
        have := (hG _ (mem_rect hz₀'.1 hc')).continuousAt
        exact ContinuousAt.comp (g := G) (f := fun x : ℝ => (x : ℂ) + c' * I) this (by fun_prop)
      exact hGc'.sub (continuousAt_const.mul (continuousAt_edge_integral hgc hz₀'.1 hc' hα hb))
    have hΦt : Filter.Tendsto (fun z : ℂ => Φ z.re) (nhdsWithin z₀ (Ioo A B ×ℂ Ico 0 c'))
        (nhds (Φ z₀.re)) :=
      ((hΦ.comp continuous_re.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
    -- J → 0
    have hpow : Filter.Tendsto (fun z : ℂ => K * (z.im ^ (1 - α) / (1 - α))) (nhds z₀) (nhds 0) := by
      have hc : ContinuousAt (fun z : ℂ => K * (z.im ^ (1 - α) / (1 - α))) z₀ := by
        apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.div_const
        exact (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp continuous_im.continuousAt
      have hv : K * (z₀.im ^ (1 - α) / (1 - α)) = 0 := by
        rw [h0, Real.zero_rpow (by linarith : (1 - α) ≠ 0)]; simp
      convert hc.tendsto using 2
      exact hv.symm
    have hJt : Filter.Tendsto J (nhdsWithin z₀ (Ioo A B ×ℂ Ico 0 c')) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (hpow.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [mem_reProdIm] at hz
      exact norm_slice_integral_le hz.1 ⟨hz.2.1, hz.2.2.le⟩ hc' hα hb
    have hJ0 : J z₀ = 0 := by simp only [hJdef, h0, intervalIntegral.integral_same]
    have hsum := hΦt.add (hJt.const_mul I)
    rw [mul_zero, add_zero] at hsum
    have hFz₀ : F z₀ = Φ z₀.re := by rw [rep z₀ hz₀, hJ0, mul_zero, add_zero]
    show Filter.Tendsto F _ _
    rw [hFz₀]
    exact hsum.congr' (eventually_nhdsWithin_of_forall fun z hz => (rep z hz).symm)

/-! ### Part 3: iteration N + 1/2 → 1/2 and the main statement. -/

theorem shrink_step {a b e a' b' e' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo a b ×ℂ Ioo 0 e, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo a b ×ℂ Ioo 0 e))
    (ha : a < a') (hb' : b' < b) (he : e' ∈ Ioo 0 e) (hα : 1 < α) (hK : 0 ≤ K)
    (hb : ∀ z ∈ Ioo a b ×ℂ Ioo 0 e, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∃ K', 0 ≤ K' ∧ ∀ z ∈ Ioo a' b' ×ℂ Ioo 0 e', ‖G z‖ ≤ K' * z.im ^ (-(α - 1)) := by
  obtain ⟨K', hK', hB⟩ := step_bound hG hgc ha hb' he hα hK hb
  refine ⟨K', hK', fun z hz => ?_⟩
  rw [mem_reProdIm] at hz
  have := hB z.re ⟨hz.1.1.le, hz.1.2.le⟩ z.im ⟨hz.2.1, hz.2.2.le⟩
  rwa [re_add_im] at this

/-- **B3b+ (main statement).** `f` holomorphic on `Ioo A B ×ℂ Ioo 0 c` with `‖f‖ ≤ K·y^(-N)` has an
`(N+1)`-fold primitive chain `G` (`G 0 = f`, `G (k+1)' = G k`) whose top member `G (N+1)`, extended to the
edge by its vertical limit, is continuous on `Ioo A' B' ×ℂ Ico 0 c'` for some `A < A' < B' < B`, `0 < c' < c`. -/
theorem iterated_edge {A B c K : ℝ} {N : ℕ} {f : ℂ → ℂ} (hAB : A < B) (hc : 0 < c) (hK : 0 ≤ K)
    (hf : DifferentiableOn ℂ f (Ioo A B ×ℂ Ioo 0 c))
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖f z‖ ≤ K * z.im ^ (-(N : ℝ))) :
    ∃ G : ℕ → ℂ → ℂ, G 0 = f ∧ (∀ k, DifferentiableOn ℂ (G k) (Ioo A B ×ℂ Ioo 0 c)) ∧
      (∀ k, ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt (G (k + 1)) (G k z) z) ∧
      ∃ A' B' c', A < A' ∧ A' < B' ∧ B' < B ∧ 0 < c' ∧ c' < c ∧
        ContinuousOn (fun z : ℂ => if 0 < z.im then G (N + 1) z
          else G (N + 1) (z.re + c' * I) - I * ∫ t in (0:ℝ)..c', G N (z.re + t * I))
          (Ioo A' B' ×ℂ Ico 0 c') := by
  obtain ⟨G, hG0, hG⟩ := B3b.exists_iterated_primitive ordConnected_Ioo ordConnected_Ioo rect_open hf
  set d : ℝ := (B - A) / 3 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = A + d - d / ((k : ℝ) + 2) := ⟨_, fun k => rfl⟩
  obtain ⟨b, hbk⟩ : ∃ b : ℕ → ℝ, ∀ k, b k = B - d + d / ((k : ℝ) + 2) := ⟨_, fun k => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ k, e k = c / ((k : ℝ) + 2) := ⟨_, fun k => rfl⟩
  have hk2 : ∀ k : ℕ, (1 : ℝ) < (k : ℝ) + 2 := fun k => by
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have hk2' : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 2 := fun k => by linarith [hk2 k]
  have aA : ∀ k, A < a k := fun k => by rw [ha]; have := div_lt_self hd (hk2 k); linarith
  have bB : ∀ k, b k < B := fun k => by
    rw [hbk]; have := div_lt_self hd (hk2 k); linarith
  have ab : ∀ k, a k < b k := fun k => by
    rw [ha, hbk]; have := div_pos hd (hk2' k); linarith [hd_def]
  have e0 : ∀ k, 0 < e k := fun k => by rw [he]; exact div_pos hc (hk2' k)
  have ec : ∀ k, e k < c := fun k => by rw [he]; exact div_lt_self hc (hk2 k)
  have mono : ∀ k : ℕ, d / (((k + 1 : ℕ) : ℝ) + 2) < d / ((k : ℝ) + 2) := fun k => by
    rw [Nat.cast_succ]; exact div_lt_div_of_pos_left hd (hk2' k) (by linarith)
  have monoc : ∀ k : ℕ, c / (((k + 1 : ℕ) : ℝ) + 2) < c / ((k : ℝ) + 2) := fun k => by
    rw [Nat.cast_succ]; exact div_lt_div_of_pos_left hc (hk2' k) (by linarith)
  have sub : ∀ k, Ioo (a k) (b k) ×ℂ Ioo 0 (e k) ⊆ Ioo A B ×ℂ Ioo 0 c := fun k z hz => by
    rw [mem_reProdIm] at hz ⊢
    exact ⟨⟨(aA k).trans hz.1.1, hz.1.2.trans (bB k)⟩, hz.2.1, hz.2.2.trans (ec k)⟩
  have claim : ∀ k : ℕ, k ≤ N → ∃ Kk : ℝ, 0 ≤ Kk ∧ ∀ z ∈ Ioo (a k) (b k) ×ℂ Ioo 0 (e k),
      ‖G k z‖ ≤ Kk * z.im ^ (-((N : ℝ) + 1 / 2 - (k : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨K * c ^ ((1 : ℝ) / 2), mul_nonneg hK (Real.rpow_nonneg hc.le _), fun z hz => ?_⟩
      have hzR := sub 0 hz
      have hzR' := hzR
      rw [mem_reProdIm] at hzR'
      have hy : 0 < z.im := hzR'.2.1
      have hyc : z.im ≤ c := hzR'.2.2.le
      have e1 : z.im ^ (-(N : ℝ)) =
          z.im ^ ((1 : ℝ) / 2) * z.im ^ (-((N : ℝ) + 1 / 2 - ((0 : ℕ) : ℝ))) := by
        rw [← Real.rpow_add hy]; congr 1; simp only [Nat.cast_zero]; ring
      have hhalf : z.im ^ ((1 : ℝ) / 2) ≤ c ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hy.le hyc (by norm_num)
      have hp : 0 ≤ z.im ^ (-((N : ℝ) + 1 / 2 - ((0 : ℕ) : ℝ))) := Real.rpow_nonneg hy.le _
      calc ‖G 0 z‖ = ‖f z‖ := by rw [hG0]
        _ ≤ K * z.im ^ (-(N : ℝ)) := hb z hzR
        _ = K * (z.im ^ ((1 : ℝ) / 2) * z.im ^ (-((N : ℝ) + 1 / 2 - ((0 : ℕ) : ℝ)))) := by rw [e1]
        _ ≤ K * (c ^ ((1 : ℝ) / 2) * z.im ^ (-((N : ℝ) + 1 / 2 - ((0 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hp) hK
        _ = K * c ^ ((1 : ℝ) / 2) * z.im ^ (-((N : ℝ) + 1 / 2 - ((0 : ℕ) : ℝ))) := by ring
    | succ k ih =>
      intro hk
      obtain ⟨Kk, hKk, hbk'⟩ := ih (by omega)
      have hkN : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
      have hα : 1 < (N : ℝ) + 1 / 2 - (k : ℝ) := by linarith
      have haa : a k < a (k + 1) := by rw [ha, ha]; linarith [mono k]
      have hbb : b (k + 1) < b k := by rw [hbk, hbk]; linarith [mono k]
      have hee : e (k + 1) ∈ Ioo 0 (e k) := ⟨e0 _, by rw [he, he]; exact monoc k⟩
      obtain ⟨K', hK', hB⟩ := shrink_step (G := G (k + 1)) (g := G k)
        (fun z hz => (hG k).2 z (sub k hz)) (((hG k).1.mono (sub k)).continuousOn)
        haa hbb hee hα hKk hbk'
      refine ⟨K', hK', fun z hz => ?_⟩
      have ex : (-((N : ℝ) + 1 / 2 - ((k + 1 : ℕ) : ℝ))) = -(((N : ℝ) + 1 / 2 - (k : ℝ)) - 1) := by
        rw [Nat.cast_succ]; ring
      rw [ex]
      exact hB z hz
  obtain ⟨KN, hKN, hbN⟩ := claim N le_rfl
  have hc' : e N / 2 ∈ Ioo 0 (e N) := ⟨by linarith [e0 N], by linarith [e0 N]⟩
  have hαN : (N : ℝ) + 1 / 2 - (N : ℝ) < 1 := by linarith
  have hcont := edge_continuousOn (G := G (N + 1)) (g := G N)
    (fun z hz => (hG N).2 z (sub N hz)) (((hG N).1.mono (sub N)).continuousOn) hc' hαN hbN
  refine ⟨G, hG0, fun k => (hG k).1, fun k => (hG k).2, a N, b N, e N / 2, aA N, ab N, bB N,
    by linarith [e0 N], by linarith [e0 N, ec N], hcont⟩

end B3bplus
end PartPrimitive

section PartPoly

open MeasureTheory Set
open scoped ContDiff

theorem ContDiff.iteratedDeriv {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m h

theorem Continuous.ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ} (h : Continuous f) :
    Continuous (fun x => (f x : ℂ)) :=
  Complex.continuous_ofReal.comp h

theorem ContinuousAt.ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x : α}
    (h : ContinuousAt f x) : ContinuousAt (fun x => (f x : ℂ)) x :=
  Complex.continuous_ofReal.continuousAt.comp h

theorem HasCompactSupport.ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (h : HasCompactSupport f) : HasCompactSupport (fun x => (f x : ℂ)) :=
  h.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

namespace B4a

private lemma cd_at {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n f x :=
  (contDiff_infty.mp h n).contDiffAt

private lemma tsupp_iter {f : ℝ → ℝ} :
    ∀ m : ℕ, tsupport (iteratedDeriv m f) ⊆ tsupport f
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupp_iter m)

private lemma zero_of_not_tsupport {f : ℝ → ℝ} {x : ℝ} (h : x ∉ tsupport f) : f x = 0 := by
  by_contra hne
  exact h (subset_closure hne)

private lemma tsupport_sub {f g : ℝ → ℝ} : tsupport (f - g) ⊆ tsupport f ∪ tsupport g := by
  refine closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g))
  intro x hx
  by_contra h
  simp only [Set.mem_union, not_or] at h
  exact hx (by simp [Pi.sub_apply, zero_of_not_tsupport h.1, zero_of_not_tsupport h.2])

private lemma hcs_sub {f g : ℝ → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (f - g) :=
  (hf.isCompact.union hg.isCompact).of_isClosed_subset (isClosed_tsupport _) tsupport_sub

private lemma hcs_iter {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∀ m : ℕ, HasCompactSupport (iteratedDeriv m f)
  | 0 => by simpa using hf
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact (hcs_iter hf m).deriv

private lemma exists_bump_in_ioo {A B : ℝ} (hAB : A < B) :
    ∃ χ₀ : ℝ → ℝ, ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧
      tsupport χ₀ ⊆ Ioo A B ∧ ∫ x, χ₀ x = 1 := by
  let b : ContDiffBump ((A + B) / 2) :=
    ⟨(B - A) / 6, (B - A) / 3, by linarith, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  have hr : b.rOut = (B - A) / 3 := rfl
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro x hx
  rcases hx with ⟨h1, h2⟩
  exact ⟨by linarith [hr], by linarith [hr]⟩

private lemma exists_antideriv_of_zero_integral {A B : ℝ}
    {θ : ℝ → ℝ} (hθ_diff : ContDiff ℝ ∞ θ) (hθ_supp : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ Ioo A B) (hθ_int : ∫ x, θ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo A B ∧ ∀ x, HasDerivAt ψ (θ x) x := by
  by_cases hne : (tsupport θ).Nonempty
  · have hcomp : IsCompact (tsupport θ) := hθ_supp.isCompact
    let a : ℝ := sInf (tsupport θ)
    let b : ℝ := sSup (tsupport θ)
    have ha_mem : a ∈ tsupport θ := hcomp.sInf_mem hne
    have hb_mem : b ∈ tsupport θ := hcomp.sSup_mem hne
    have h_ab : a ≤ b := csInf_le hcomp.bddBelow hb_mem
    have hA_lt_a : A < a := (hθ_sub ha_mem).1
    have hb_lt_B : b < B := (hθ_sub hb_mem).2
    have h_supp_ab : tsupport θ ⊆ Icc a b :=
      fun x hx => ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
    have h_zero_of_not_mem : ∀ x ∉ Icc a b, θ x = 0 := by
      intro x hx
      by_contra hθx
      exact hx (h_supp_ab (subset_closure hθx))
    let ψ : ℝ → ℝ := fun x => ∫ t in (A - 1)..x, θ t
    have h_deriv_at : ∀ x, HasDerivAt ψ (θ x) x := fun x =>
      (hθ_diff.continuous.integral_hasStrictDerivAt (A - 1) x).hasDerivAt
    have h_diff : Differentiable ℝ ψ := fun x => (h_deriv_at x).differentiableAt
    have h_smooth : ContDiff ℝ ∞ ψ := by
      rw [contDiff_infty_iff_deriv]
      refine ⟨h_diff, ?_⟩
      have h_eq : deriv ψ = θ := funext fun x => (h_deriv_at x).deriv
      simpa [h_eq] using hθ_diff
    have h_psi_support : Function.support ψ ⊆ Icc a b := by
      intro x hx
      by_contra hx_icc
      simp only [Set.mem_Icc, not_and_or, not_le] at hx_icc
      rcases hx_icc with hx_lt_a | hx_gt_b
      · have h_psi_zero : ψ x = 0 := by
          dsimp [ψ]
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
          · simp
          intro t ht
          rw [Set.mem_uIcc] at ht
          apply h_zero_of_not_mem
          rintro ⟨ht1, _⟩
          rcases ht with ht | ht <;> linarith [ht.1, ht.2]
        exact hx h_psi_zero
      · have h_split : ψ x = (∫ t in (A - 1)..b, θ t) + (∫ t in b..x, θ t) := by
          dsimp [ψ]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hθ_diff.continuous.intervalIntegrable (A - 1) b)
            (hθ_diff.continuous.intervalIntegrable b x)).symm
        have h_left_zero : ∫ t in (A - 1)..b, θ t = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
              h_zero_of_not_mem t (fun h' => ht (Set.mem_Ioc.mpr ⟨by linarith [h'.1], h'.2⟩))), hθ_int]
        have h_right_zero : ∫ t in b..x, θ t = 0 := by
          rw [intervalIntegral.integral_of_le hx_gt_b.le]
          exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht =>
            h_zero_of_not_mem t (fun h' => by linarith [h'.2, ht.1]))
        have h_psi_zero : ψ x = 0 := by linarith
        exact hx h_psi_zero
    have h_tsup : tsupport ψ ⊆ Ioo A B := by
      intro x hx
      have hx_icc : x ∈ Icc a b := closure_minimal h_psi_support isClosed_Icc hx
      exact ⟨by linarith [hx_icc.1], by linarith [hx_icc.2]⟩
    have h_csupp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc h_psi_support
    exact ⟨ψ, h_smooth, h_csupp, h_tsup, h_deriv_at⟩
  · refine ⟨fun _ => 0, contDiff_const,
    HasCompactSupport.of_support_subset_isCompact isCompact_empty (fun x hx => hx rfl), ?_, fun x => ?_⟩
    · simp [tsupport]
    · have hθx : θ x = 0 := by
        by_contra hne_x
        exact hne ⟨x, subset_closure hne_x⟩
      simpa [hθx] using hasDerivAt_const x (0 : ℝ)

private lemma eqOn_zero_of_integral_contDiff_mul_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, (φ x : ℂ) * u x = 0) :
    ∀ x ∈ Ioo A B, u x = 0 := by
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo A B → u x = 0 := by
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
      (hu.locallyIntegrableOn measurableSet_Ioo) ?_
    intro g hg hcg hsub
    simpa [Complex.real_smul] using h g hg hcg hsub
  have hae_res : u =ᵐ[volume.restrict (Ioo A B)] 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hae
  have heq : EqOn u 0 (Ioo A B) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae_res isOpen_Ioo hu continuousOn_const
  intro x hx
  exact heq hx

private lemma integrable_bump_mul_continuousOn {A B : ℝ} {χ₀ : ℝ → ℝ} {u : ℝ → ℂ}
    (hχ₀_diff : ContDiff ℝ ∞ χ₀) (hχ₀_supp : HasCompactSupport χ₀)
    (hχ₀_sub : tsupport χ₀ ⊆ Ioo A B) (hu : ContinuousOn u (Ioo A B)) :
    Integrable (fun x : ℝ => (χ₀ x : ℂ) * u x) := by
  let f : ℝ → ℂ := fun x => (χ₀ x : ℂ) * (if hx : x ∈ Ioo A B then u x else 0)
  have hf_eq : (fun x : ℝ => (χ₀ x : ℂ) * u x) = f := by
    ext x
    by_cases hx : x ∈ Ioo A B
    · simp only [f]
      rw [dif_pos hx]
    · have hχ_zero : χ₀ x = 0 := by
        by_contra hne
        exact hx (hχ₀_sub (subset_closure hne))
      simp [f, hχ_zero]
  rw [hf_eq]
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ioo A B
    · have h_ev : f =ᶠ[nhds x] fun y => (χ₀ y : ℂ) * u y := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        simp only [f]
        rw [dif_pos hy]
      rw [continuousAt_congr h_ev]
      exact (hχ₀_diff.continuous.continuousAt.ofReal).mul (hu.continuousAt (isOpen_Ioo.mem_nhds hx))
    · have h_ev : f =ᶠ[nhds x] fun _ => 0 := by
        have h_open : IsOpen (tsupport χ₀)ᶜ := isClosed_tsupport χ₀ |>.isOpen_compl
        have hx_mem : x ∈ (tsupport χ₀)ᶜ := fun h => hx (hχ₀_sub h)
        filter_upwards [h_open.mem_nhds hx_mem] with y hy
        have hy_zero : χ₀ y = 0 := by
          by_contra hne
          exact hy (subset_closure hne)
        simp [f, hy_zero]
      rw [continuousAt_congr h_ev]
      exact continuousAt_const
  · refine hχ₀_supp.mono ?_
    intro x hx
    by_contra hne
    have hχ_zero : χ₀ x = 0 := by
      by_contra hne2
      exact hne hne2
    exact hx (by simp [f, hχ_zero])

/-- Part 1 (base case, du Bois-Reymond): weak derivative zero ⇒ constant. -/
theorem exists_const_of_integral_deriv_mul_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((deriv φ x : ℝ) : ℂ) * u x = 0) :
    ∃ c : ℂ, ∀ x ∈ Ioo A B, u x = c := by
  by_cases hAB : A < B
  · obtain ⟨χ₀, hχ₀_diff, hχ₀_supp, hχ₀_sub, hχ₀_int⟩ := exists_bump_in_ioo hAB
    let c : ℂ := ∫ x, (χ₀ x : ℂ) * u x
    have hint_χu : Integrable (fun x : ℝ => (χ₀ x : ℂ) * u x) :=
      integrable_bump_mul_continuousOn hχ₀_diff hχ₀_supp hχ₀_sub hu
    have h_zero_diff : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
        ∫ x, (φ x : ℂ) * (u x - c) = 0 := by
      intro φ hφ_diff hφ_supp hφ_sub
      let θ : ℝ → ℝ := fun x => φ x - (∫ t, φ t) * χ₀ x
      have hθ_diff : ContDiff ℝ ∞ θ :=
        hφ_diff.sub (contDiff_const.mul hχ₀_diff)
      have hθ_supp : HasCompactSupport θ :=
        hcs_sub hφ_supp (hχ₀_supp.mul_left (f := fun _ => (∫ t, φ t)))
      have hθ_sub : tsupport θ ⊆ Ioo A B := by
        intro x hx
        have h_or : x ∈ tsupport φ ∨ x ∈ tsupport (fun t => (∫ s, φ s) * χ₀ t) := by
          have : θ = φ - fun t => (∫ s, φ s) * χ₀ t := rfl
          rw [this] at hx
          exact tsupport_sub hx
        rcases h_or with h1 | h2
        · exact hφ_sub h1
        · exact hχ₀_sub (tsupport_mul_subset_right h2)
      have hint_φ : Integrable φ := hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp
      have hint_χ₀ : Integrable χ₀ := hχ₀_diff.continuous.integrable_of_hasCompactSupport hχ₀_supp
      have hθ_int : ∫ x, θ x = 0 := by
        dsimp [θ]
        rw [integral_sub hint_φ (hint_χ₀.const_mul _), integral_const_mul, hχ₀_int, mul_one,
          sub_self]
      obtain ⟨ψ, hψ_diff, hψ_supp, hψ_sub, hψ_deriv⟩ :=
        exists_antideriv_of_zero_integral hθ_diff hθ_supp hθ_sub hθ_int
      have h_deriv_eq : deriv ψ = θ := funext fun x => (hψ_deriv x).deriv
      have hθu : ∫ x, (θ x : ℂ) * u x = 0 := by
        have := h ψ hψ_diff hψ_supp hψ_sub
        simpa [h_deriv_eq] using this
      have hint_φu : Integrable (fun x : ℝ => (φ x : ℂ) * u x) :=
        integrable_bump_mul_continuousOn hφ_diff hφ_supp hφ_sub hu
      have hθu_expand : ∫ x, (θ x : ℂ) * u x =
          (∫ x, (φ x : ℂ) * u x) - ((∫ t, φ t : ℝ) : ℂ) * c := by
        have h_pt : (fun x : ℝ => (θ x : ℂ) * u x) =
            fun x => (φ x : ℂ) * u x - ((∫ t, φ t : ℝ) : ℂ) * ((χ₀ x : ℂ) * u x) := by
          ext x
          dsimp [θ]
          push_cast
          ring
        rw [h_pt, integral_sub hint_φu (hint_χu.const_mul _), integral_const_mul]
      have h_φu_eq : ∫ x, (φ x : ℂ) * u x = ((∫ t, φ t : ℝ) : ℂ) * c := by
        rw [hθu_expand] at hθu
        exact sub_eq_zero.mp hθu
      have hint_φc : Integrable (fun x : ℝ => (φ x : ℂ) * c) :=
        (hint_φ.ofReal).mul_const c
      have h_φc_eq : ∫ x, (φ x : ℂ) * c = ((∫ t, φ t : ℝ) : ℂ) * c := by
        rw [integral_mul_const, integral_complex_ofReal]
      have h_pt2 : (fun x : ℝ => (φ x : ℂ) * (u x - c)) =
          fun x => (φ x : ℂ) * u x - (φ x : ℂ) * c := by
        ext x
        ring
      rw [h_pt2, integral_sub hint_φu hint_φc, h_φu_eq, h_φc_eq, sub_self]
    have hu_sub_c : ContinuousOn (fun x => u x - c) (Ioo A B) :=
      hu.sub continuousOn_const
    have h_zero : ∀ x ∈ Ioo A B, u x - c = 0 :=
      eqOn_zero_of_integral_contDiff_mul_eq_zero hu_sub_c h_zero_diff
    exact ⟨c, fun x hx => sub_eq_zero.mp (h_zero x hx)⟩
  · exact ⟨0, fun x hx => by simp at hx; linarith⟩

private lemma integral_iteratedDeriv_mul_pow_eq {φ : ℝ → ℝ}
    (hφ_diff : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    ∀ k : ℕ, ∫ x : ℝ, ((iteratedDeriv k φ x : ℝ) : ℂ) * (x : ℂ) ^ k =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * ∫ x : ℝ, (φ x : ℂ)
  | 0 => by simp
  | k + 1 => by
    let g : ℝ → ℝ := fun x => iteratedDeriv k φ x
    have hg_diff : ContDiff ℝ ∞ g := hφ_diff.iteratedDeriv k
    have hg_d : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg_diff).1
    have hgs : HasCompactSupport g := hcs_iter hφ_supp k
    have hdg_cont : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg_diff).2.continuous
    let f : ℝ → ℝ := fun x => g x * x ^ (k + 1)
    have hf_hasDeriv : ∀ x, HasDerivAt f (deriv f x) x := by
      intro x
      exact (((hg_d x).hasDerivAt.mul (hasDerivAt_pow (k + 1) x)).differentiableAt).hasDerivAt
    have hf_cont : Continuous f := hg_diff.continuous.mul (continuous_pow (k + 1))
    have hf_supp : HasCompactSupport f := hgs.mul_right (f' := fun x : ℝ => x ^ (k + 1))
    have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
    have hderiv_f_cont : Continuous (deriv f) := by
      have h_eq : deriv f = fun x => deriv g x * x ^ (k + 1) + g x * ((k + 1 : ℝ) * x ^ k) := by
        ext x
        have h0 := ((hg_d x).hasDerivAt.mul (hasDerivAt_pow (k + 1) x)).deriv
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h0
        exact h0
      rw [h_eq]
      exact (hdg_cont.mul (continuous_pow (k + 1))).add
        (hg_diff.continuous.mul (continuous_const.mul (continuous_pow k)))
    have hderiv_f_supp : HasCompactSupport (deriv f) := hf_supp.deriv
    have hderiv_f_int : Integrable (deriv f) :=
      hderiv_f_cont.integrable_of_hasCompactSupport hderiv_f_supp
    have h_int_deriv_zero : ∫ x, deriv f x = 0 :=
      MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hf_hasDeriv hderiv_f_int hf_int
    have h_deriv_split : ∫ x : ℝ, deriv f x =
        (∫ x : ℝ, deriv g x * x ^ (k + 1)) + ((k + 1 : ℝ) * ∫ x : ℝ, g x * x ^ k) := by
      have h_eq : (fun x : ℝ => deriv f x) =
          fun x => deriv g x * x ^ (k + 1) + (k + 1 : ℝ) * (g x * x ^ k) := by
        ext x
        have h1 : deriv f x = deriv g x * x ^ (k + 1) + g x * ((k + 1 : ℝ) * x ^ k) := by
          have h0 := ((hg_d x).hasDerivAt.mul (hasDerivAt_pow (k + 1) x)).deriv
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h0
          exact h0
        rw [h1]
        ring
      rw [h_eq, integral_add]
      · rw [integral_const_mul]
      · exact (hdg_cont.mul (continuous_pow (k + 1))).integrable_of_hasCompactSupport
          (hgs.deriv.mul_right (f' := fun x : ℝ => x ^ (k + 1)))
      · exact ((hg_diff.continuous.mul (continuous_pow k)).integrable_of_hasCompactSupport
          (hgs.mul_right (f' := fun x : ℝ => x ^ k))).const_mul _
    have h_real_ibp : ∫ x : ℝ, deriv g x * x ^ (k + 1) =
        -((k + 1 : ℝ) * ∫ x : ℝ, g x * x ^ k) := by
      linarith
    have h_iter_eq : ∀ x : ℝ, iteratedDeriv (k + 1) φ x = deriv g x := fun x =>
      congrFun iteratedDeriv_succ x
    have h_lhs : (∫ x : ℝ, ((iteratedDeriv (k + 1) φ x : ℝ) : ℂ) * (x : ℂ) ^ (k + 1)) =
        -((k + 1 : ℂ) * ∫ x : ℝ, ((g x : ℝ) : ℂ) * (x : ℂ) ^ k) := by
      have h_pt : (fun x : ℝ => ((iteratedDeriv (k + 1) φ x : ℝ) : ℂ) * (x : ℂ) ^ (k + 1)) =
          fun x => (((deriv g x * x ^ (k + 1) : ℝ) : ℂ)) := by
        ext x
        simp [h_iter_eq x]
      have h_eq2 : (∫ x : ℝ, g x * x ^ k : ℝ) =
          ∫ x : ℝ, ((g x : ℝ) : ℂ) * (x : ℂ) ^ k := by
        have h_pt2 : (fun x : ℝ => (((g x * x ^ k : ℝ) : ℂ))) =
            fun x => ((g x : ℝ) : ℂ) * (x : ℂ) ^ k := by
          ext x
          push_cast
          try rfl
        rw [← h_pt2, integral_complex_ofReal]
      rw [h_pt, integral_complex_ofReal, h_real_ibp, ← h_eq2]
      push_cast
      try ring
    rw [h_lhs, integral_iteratedDeriv_mul_pow_eq hφ_diff hφ_supp k]
    rw [Nat.factorial_succ]
    push_cast
    ring

private lemma exists_poly_aux {A B : ℝ} (hAB : A < B) :
    ∀ (m : ℕ) {u : ℝ → ℂ}, ContinuousOn u (Ioo A B) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
        ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = 0) →
      ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, u x = ∑ i, a i * (x : ℂ) ^ (i : ℕ)
  | 0, u, hu, h => by
    refine ⟨fun i => Fin.elim0 i, fun x hx => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact eqOn_zero_of_integral_contDiff_mul_eq_zero hu (by simpa using h) x hx
  | m + 1, u, hu, h1 => by
    obtain ⟨χ₀, hχ₀_diff, hχ₀_supp, hχ₀_sub, hχ₀_int⟩ := exists_bump_in_ioo hAB
    let c : ℂ := ∫ x, ((iteratedDeriv m χ₀ x : ℝ) : ℂ) * u x
    have h_θ_step : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ Ioo A B → ∫ x, θ x = 0 →
        ∫ x, ((iteratedDeriv m θ x : ℝ) : ℂ) * u x = 0 := by
      intro θ hθ_diff hθ_supp hθ_sub hθ_int
      obtain ⟨ψ, hψ_diff, hψ_supp, hψ_sub, hψ_deriv⟩ :=
        exists_antideriv_of_zero_integral hθ_diff hθ_supp hθ_sub hθ_int
      have h_deriv_eq : deriv ψ = θ := funext fun x => (hψ_deriv x).deriv
      have h_iter_eq : iteratedDeriv m θ = iteratedDeriv (m + 1) ψ := by
        rw [← h_deriv_eq, iteratedDeriv_succ']
      rw [h_iter_eq]
      exact h1 ψ hψ_diff hψ_supp hψ_sub
    have h_φ_step : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo A B →
        ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = ((∫ t, φ t : ℝ) : ℂ) * c := by
      intro φ hφ_diff hφ_supp hφ_sub
      let θ : ℝ → ℝ := fun x => φ x - (∫ t, φ t) * χ₀ x
      have hθ_diff : ContDiff ℝ ∞ θ := hφ_diff.sub (contDiff_const.mul hχ₀_diff)
      have hθ_supp : HasCompactSupport θ := hcs_sub hφ_supp (hχ₀_supp.mul_left (f := fun _ => (∫ t, φ t)))
      have hθ_sub : tsupport θ ⊆ Ioo A B := by
        intro x hx
        have hx' : x ∈ tsupport (φ - fun t => (∫ s, φ s) * χ₀ t) := hx
        rcases tsupport_sub hx' with h1 | h2
        · exact hφ_sub h1
        · exact hχ₀_sub (tsupport_mul_subset_right h2)
      have hint_φ : Integrable φ := hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp
      have hint_χ₀ : Integrable χ₀ := hχ₀_diff.continuous.integrable_of_hasCompactSupport hχ₀_supp
      have hθ_int : ∫ x, θ x = 0 := by
        dsimp [θ]
        rw [integral_sub hint_φ (hint_χ₀.const_mul _), integral_const_mul, hχ₀_int, mul_one,
          sub_self]
      have hθu : ∫ x, ((iteratedDeriv m θ x : ℝ) : ℂ) * u x = 0 :=
        h_θ_step θ hθ_diff hθ_supp hθ_sub hθ_int
      have h_dm_φ : Continuous (fun x => iteratedDeriv m φ x) :=
        (hφ_diff.iteratedDeriv m).continuous
      have h_dm_φ_supp : HasCompactSupport (fun x => iteratedDeriv m φ x) :=
        hcs_iter hφ_supp m
      have h_dm_χ₀ : Continuous (fun x => iteratedDeriv m χ₀ x) :=
        (hχ₀_diff.iteratedDeriv m).continuous
      have h_dm_χ₀_supp : HasCompactSupport (fun x => iteratedDeriv m χ₀ x) :=
        hcs_iter hχ₀_supp m
      have hint_1 : Integrable (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x) :=
        integrable_bump_mul_continuousOn (hφ_diff.iteratedDeriv m) h_dm_φ_supp ((tsupp_iter m).trans hφ_sub) hu
      have hint_2 : Integrable (fun x : ℝ => ((iteratedDeriv m χ₀ x : ℝ) : ℂ) * u x) :=
        integrable_bump_mul_continuousOn (hχ₀_diff.iteratedDeriv m) h_dm_χ₀_supp ((tsupp_iter m).trans hχ₀_sub) hu
      have h_iter_θ : ∀ x, iteratedDeriv m θ x =
          iteratedDeriv m φ x - (∫ t, φ t) * iteratedDeriv m χ₀ x := by
        intro x
        dsimp [θ]
        have h_sub_id : (fun y => φ y - (∫ t, φ t) * χ₀ y) =
            φ - fun y => (∫ t, φ t) * χ₀ y := rfl
        rw [h_sub_id, iteratedDeriv_sub (cd_at hφ_diff m x)
          (cd_at (contDiff_const.mul hχ₀_diff) m x),
          iteratedDeriv_const_mul _ (cd_at hχ₀_diff m x)]
      have h_pt : (fun x : ℝ => ((iteratedDeriv m θ x : ℝ) : ℂ) * u x) =
          fun x => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x -
            ((∫ t, φ t : ℝ) : ℂ) * (((iteratedDeriv m χ₀ x : ℝ) : ℂ) * u x) := by
        ext x
        rw [h_iter_θ x]
        push_cast
        ring
      rw [h_pt, integral_sub hint_1 (hint_2.const_mul _), integral_const_mul] at hθu
      exact sub_eq_zero.mp hθu
    have hm_fact_ne : (m.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    let coef : ℂ := (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * c
    let p : ℝ → ℂ := fun x => coef * (x : ℂ) ^ m
    have hp_cont : Continuous p := continuous_const.mul (Complex.continuous_ofReal.pow m)
    have h_sub_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo A B →
        ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * (u x - p x) = 0 := by
      intro φ hφ_diff hφ_supp hφ_sub
      have h_dm_φ : Continuous (fun x => iteratedDeriv m φ x) :=
        (hφ_diff.iteratedDeriv m).continuous
      have h_dm_φ_supp : HasCompactSupport (fun x => iteratedDeriv m φ x) :=
        hcs_iter hφ_supp m
      have hint_u : Integrable (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x) :=
        integrable_bump_mul_continuousOn (hφ_diff.iteratedDeriv m) h_dm_φ_supp ((tsupp_iter m).trans hφ_sub) hu
      have hint_p : Integrable (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * p x) :=
        (h_dm_φ.ofReal.mul hp_cont).integrable_of_hasCompactSupport
          (h_dm_φ_supp.ofReal.mul_right (f' := p))
      have h_pt : (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * (u x - p x)) =
          fun x => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x -
            ((iteratedDeriv m φ x : ℝ) : ℂ) * p x := by
        ext x
        ring
      have h_int_p : ∫ x : ℝ, ((iteratedDeriv m φ x : ℝ) : ℂ) * p x =
          ((∫ t, φ t : ℝ) : ℂ) * c := by
        have h_pt_p : (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * p x) =
            fun x => coef * (((iteratedDeriv m φ x : ℝ) : ℂ) * (x : ℂ) ^ m) := by
          ext x
          dsimp [p]
          ring
        rw [h_pt_p, integral_const_mul, integral_iteratedDeriv_mul_pow_eq hφ_diff hφ_supp m]
        dsimp [coef]
        have h_pow_even : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          simp
        have h_inv_mul : (m.factorial : ℂ)⁻¹ * (m.factorial : ℂ) = 1 :=
          inv_mul_cancel₀ hm_fact_ne
        calc
          (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * c *
              ((-1 : ℂ) ^ m * (m.factorial : ℂ) * ∫ x : ℝ, (φ x : ℂ))
            = (∫ x : ℝ, (φ x : ℂ)) * c *
                (((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m.factorial : ℂ)⁻¹ * (m.factorial : ℂ))) := by
              ring
          _ = (∫ x : ℝ, (φ x : ℂ)) * c := by
              rw [h_pow_even, h_inv_mul, one_mul, mul_one]
          _ = ((∫ t, φ t : ℝ) : ℂ) * c := by
              rw [integral_complex_ofReal]
      rw [h_pt, integral_sub hint_u hint_p, h_φ_step φ hφ_diff hφ_supp hφ_sub, h_int_p, sub_self]
    obtain ⟨a0, ha0⟩ := exists_poly_aux hAB m (hu.sub hp_cont.continuousOn) h_sub_zero
    refine ⟨Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) a0 coef, fun x hx => ?_⟩
    rw [Fin.sum_univ_castSucc]
    have h_prev : (∑ i : Fin m, Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) a0 coef (Fin.castSucc i) * (x : ℂ) ^ ((Fin.castSucc i : Fin (m + 1)) : ℕ)) =
        ∑ i : Fin m, a0 i * (x : ℂ) ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.snoc_castSucc]
    have h_last : Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) a0 coef (Fin.last m) * (x : ℂ) ^ ((Fin.last m : Fin (m + 1)) : ℕ) = p x := by
      simp [Fin.snoc_last, p]
    rw [h_prev, h_last]
    have h_u_sub : u x - p x = ∑ i : Fin m, a0 i * (x : ℂ) ^ (i : ℕ) := ha0 x hx
    rw [← h_u_sub]
    ring

/-- Part 2: m-th weak derivative zero ⇒ polynomial of degree < m. -/
theorem exists_poly_of_integral_iteratedDeriv_mul_eq_zero {A B : ℝ} (m : ℕ) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = 0) :
    ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, u x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  by_cases hAB : A < B
  · exact exists_poly_aux hAB m hu h
  · exact ⟨fun _ => 0, fun x hx => by simp at hx; linarith⟩

end B4a
end PartPoly

section PartIBP
open Complex Set MeasureTheory
open scoped ContDiff

namespace B4

lemma tsupport_iteratedDeriv_subset {φ : ℝ → ℝ} :
    ∀ m : ℕ, tsupport (iteratedDeriv m φ) ⊆ tsupport φ
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset m)

lemma iteratedDeriv_eq_zero_of_notMem {φ : ℝ → ℝ} {x : ℝ} (h : x ∉ tsupport φ) (k : ℕ) :
    iteratedDeriv k φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hx => h (tsupport_iteratedDeriv_subset k hx))

lemma contDiff_iteratedDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m φ) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m hφ

/-- A complex derivative of `G` at `x + iy` is the real derivative of `s ↦ G (s + iy)` at `x`. -/
lemma hasDerivAt_line {G g : ℂ → ℂ} {x y : ℝ} (h : HasDerivAt G (g (x + y * I)) (x + y * I)) :
    HasDerivAt (fun s : ℝ => G (s + y * I)) (g (x + y * I)) x := by
  have h1 : HasDerivAt (fun w : ℂ => w + y * I) 1 (x : ℂ) := (hasDerivAt_id _).add_const _
  have h2 := h.comp (x : ℂ) h1
  rw [mul_one] at h2
  exact h2.comp_ofReal

/-- **One integration by parts on a horizontal segment.** -/
theorem ibp_step {a b y : ℝ} {G g : ℂ → ℂ} {φ : ℝ → ℝ}
    (hG : ∀ x ∈ uIcc a b, HasDerivAt G (g (x + y * I)) (x + y * I))
    (hgc : ContinuousOn (fun x : ℝ => g (x + y * I)) (uIcc a b))
    (hd : Differentiable ℝ φ) (hdc : Continuous (deriv φ)) (ha : φ a = 0) (hb : φ b = 0) :
    ∫ x in a..b, g (x + y * I) * (φ x : ℂ) =
      - ∫ x in a..b, G (x + y * I) * ((deriv φ x : ℝ) : ℂ) := by
  have hv : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ => (φ s : ℂ)) ((deriv φ x : ℝ) : ℂ) x :=
    fun x _ => (hd x).hasDerivAt.ofReal_comp
  have hdc' : Continuous (fun x => ((deriv φ x : ℝ) : ℂ)) := continuous_ofReal.comp hdc
  have key : ∫ x in a..b, G (x + y * I) * ((deriv φ x : ℝ) : ℂ) =
      G (b + y * I) * (φ b : ℂ) - G (a + y * I) * (φ a : ℂ) -
        ∫ x in a..b, g (x + y * I) * (φ x : ℂ) :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun s : ℝ => G (s + y * I)) (u' := fun s => g (s + y * I))
      (v := fun s : ℝ => (φ s : ℂ)) (v' := fun s => ((deriv φ s : ℝ) : ℂ))
      (fun x hx => hasDerivAt_line (hG x hx)) hv hgc.intervalIntegrable
      (hdc'.intervalIntegrable a b)
  rw [key, ha, hb]
  simp

/-- **Repeated integration by parts on a horizontal segment.** If `G (k+1)' = G k` along the
line `Im z = y` over `[a, b]` and all derivatives of the smooth `φ` vanish at `a` and `b`, then
`∫_a^b G 0 (x+iy) φ(x) dx = (-1)^m ∫_a^b G m (x+iy) φ^(m)(x) dx`. -/
theorem ibp_iter {a b y : ℝ} {G : ℕ → ℂ → ℂ} {φ : ℝ → ℝ}
    (hG : ∀ k, ∀ x ∈ uIcc a b, HasDerivAt (G (k + 1)) (G k (x + y * I)) (x + y * I))
    (hc0 : ContinuousOn (fun x : ℝ => G 0 (x + y * I)) (uIcc a b))
    (hφ : ContDiff ℝ ∞ φ) (ha : ∀ k, iteratedDeriv k φ a = 0) (hb : ∀ k, iteratedDeriv k φ b = 0)
    (m : ℕ) :
    ∫ x in a..b, G 0 (x + y * I) * (φ x : ℂ) =
      (-1) ^ m * ∫ x in a..b, G m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih]
    have hcm : ContinuousOn (fun x : ℝ => G m (x + y * I)) (uIcc a b) := by
      cases m with
      | zero => exact hc0
      | succ j => exact fun x hx => (hasDerivAt_line (hG j x hx)).continuousAt.continuousWithinAt
    have hφm : ContDiff ℝ 1 (iteratedDeriv m φ) := by
      have := contDiff_infty.mp (contDiff_iteratedDeriv hφ m) 1
      exact_mod_cast this
    have h1 := ibp_step (G := G (m + 1)) (g := G m) (φ := iteratedDeriv m φ)
      (fun x hx => hG m x hx) hcm (hφm.differentiable one_ne_zero)
      (hφm.continuous_deriv le_rfl) (ha m) (hb m)
    rw [h1, iteratedDeriv_succ, pow_succ]
    ring

/-- **Whole-line form.** For `φ` smooth with `tsupport φ ⊆ (a, b)`, the integrals over `ℝ`
satisfy `∫ G 0 (x+iy) φ(x) dx = (-1)^m ∫ G m (x+iy) φ^(m)(x) dx`. -/
theorem ibp_line {a b y : ℝ} (hab : a ≤ b) {G : ℕ → ℂ → ℂ} {φ : ℝ → ℝ}
    (hG : ∀ k, ∀ x ∈ uIcc a b, HasDerivAt (G (k + 1)) (G k (x + y * I)) (x + y * I))
    (hc0 : ContinuousOn (fun x : ℝ => G 0 (x + y * I)) (uIcc a b))
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (m : ℕ) :
    ∫ x : ℝ, G 0 (x + y * I) * (φ x : ℂ) =
      (-1) ^ m * ∫ x : ℝ, G m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) := by
  have hz : ∀ k, ∀ x, x ∉ Ioo a b → iteratedDeriv k φ x = 0 := fun k x hx =>
    iteratedDeriv_eq_zero_of_notMem (fun h => hx (hsupp h)) k
  have hfull : ∀ (F : ℝ → ℂ) (ψ : ℝ → ℝ), (∀ x, x ∉ Ioo a b → ψ x = 0) →
      ∫ x, F x * (ψ x : ℂ) = ∫ x in a..b, F x * (ψ x : ℂ) := by
    intro F ψ hψ
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [hψ x (fun h => hx (Ioo_subset_Ioc_self h)), ofReal_zero, mul_zero]
  have h0 : ∫ x : ℝ, G 0 (x + y * I) * (φ x : ℂ) = ∫ x in a..b, G 0 (x + y * I) * (φ x : ℂ) :=
    hfull _ φ (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)))
  have hm : ∫ x : ℝ, G m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) =
      ∫ x in a..b, G m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) :=
    hfull _ (iteratedDeriv m φ) (hz m)
  rw [h0, hm]
  exact ibp_iter hG hc0 hφ (fun k => hz k a (by simp)) (fun k => hz k b (by simp)) m

end B4
end PartIBP

section PartEdge
open Complex Set MeasureTheory Filter Topology

namespace B4

/-- **Edge limit of a line integral.** -/
theorem tendsto_line_integral {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Icc a b ×ℂ Icc 0 c)) {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    Tendsto (fun y : ℝ => ∫ x in a..b, F (x + y * I) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x in a..b, F (x + (0:ℝ) * I) * ψ x)) := by
  have hclid : ∀ p q t : ℝ, t ∈ Icc p q → max p (min q t) = t := fun p q t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hmem : ∀ p : ℝ × ℝ,
      ((max a (min b p.2) : ℝ) : ℂ) + ((max 0 (min c p.1) : ℝ) : ℂ) * I ∈ Icc a b ×ℂ Icc 0 c := by
    intro p
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    exact ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hc.le (min_le_left _ _)⟩⟩
  have hin : Continuous (fun p : ℝ × ℝ =>
      ((max a (min b p.2) : ℝ) : ℂ) + ((max 0 (min c p.1) : ℝ) : ℂ) * I) := by fun_prop
  have hFc : Continuous (fun p : ℝ × ℝ =>
      F (((max a (min b p.2) : ℝ) : ℂ) + ((max 0 (min c p.1) : ℝ) : ℂ) * I)) :=
    hF.comp_continuous hin hmem
  have hHc : Continuous (Function.uncurry (fun (y x : ℝ) =>
      F (((max a (min b x) : ℝ) : ℂ) + ((max 0 (min c y) : ℝ) : ℂ) * I) * ψ x)) := by
    show Continuous (fun p : ℝ × ℝ =>
      F (((max a (min b p.2) : ℝ) : ℂ) + ((max 0 (min c p.1) : ℝ) : ℂ) * I) * ψ p.2)
    exact hFc.mul (hψ.comp continuous_snd)
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hHc a b
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have heq : ∀ y ∈ Icc 0 c,
      ∫ x in a..b, F (((max a (min b x) : ℝ) : ℂ) + ((max 0 (min c y) : ℝ) : ℂ) * I) * ψ x =
        ∫ x in a..b, F (x + y * I) * ψ x := by
    intro y hy
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only [hclid _ _ _ hx, hclid _ _ _ hy]
  rw [← heq 0 ⟨le_rfl, hc.le⟩]
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT hc] with y hy
  exact heq y ⟨hy.1.le, hy.2.le⟩

end B4
end PartEdge

section PartPolyEdge
namespace B4

open Complex Set Filter Topology Polynomial

/-- A product `s ×ℂ t` of convex sets of reals is convex. -/
lemma convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) : Convex ℝ (s ×ℂ t) := by
  have h1 : Convex ℝ (Complex.reLm ⁻¹' s) := hs.linear_preimage Complex.reLm
  have h2 : Convex ℝ (Complex.imLm ⁻¹' t) := ht.linear_preimage Complex.imLm
  exact h1.inter h2

/-- **Polynomial edge forces zero.** Let `G` be a chain on `U = (a, b) × (0, c)` with
`(G (k+1))' = G k`, and let `F` be continuous on `(a, b) × [0, c)`, equal to `G (N+1)` on `U` and to a
polynomial `P` with `deg P ≤ N` on the real edge. Then `G 0 = 0` on `U`. -/
theorem zero_of_edge_poly {a b c : ℝ} {N : ℕ} {G : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {P : ℂ[X]}
    (hc : 0 < c) (hP : P.natDegree ≤ N)
    (hG : ∀ k, ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, HasDerivAt (G (k + 1)) (G k z) z)
    (hF : ContinuousOn F (Ioo a b ×ℂ Ico 0 c))
    (hFG : ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, F z = G (N + 1) z)
    (hFP : ∀ x ∈ Ioo a b, F x = P.eval (x : ℂ)) :
    ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, G 0 z = 0 := by
  have hUo : IsOpen (Ioo a b ×ℂ Ioo 0 c) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hVo : IsOpen (Ioo a b ×ℂ Ioo (-c) c) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hUV : ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, z ∈ Ioo a b ×ℂ Ioo (-c) c := by
    intro z hz
    rw [mem_reProdIm] at hz ⊢
    exact ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  -- the zero extension of `F - P` across the edge is holomorphic on `V`
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ => if 0 ≤ z.im then F z - P.eval z else 0) (Ioo a b ×ℂ Ioo (-c) c) := by
    apply B3a.differentiableOn_zero_extension hVo
    · apply (hF.sub P.continuous.continuousOn).mono
      intro z hz
      obtain ⟨hzV, hz0⟩ := hz
      rw [mem_reProdIm] at hzV ⊢
      exact ⟨hzV.1, ⟨hz0, hzV.2.2⟩⟩
    · intro z hz hpos
      have hzU : z ∈ Ioo a b ×ℂ Ioo 0 c := by
        rw [mem_reProdIm] at hz ⊢
        exact ⟨hz.1, ⟨hpos, hz.2.2⟩⟩
      have hev : F =ᶠ[𝓝 z] G (N + 1) := by
        filter_upwards [hUo.mem_nhds hzU] with w hw using hFG w hw
      exact ((hG N z hzU).differentiableAt.congr_of_eventuallyEq hev).sub
        (Polynomial.differentiableAt P)
    · intro z hz hz0
      rw [mem_reProdIm] at hz
      have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
      show F z - P.eval z = 0
      rw [← hz', hFP _ hz.1, sub_self]
  -- identity theorem: the extension vanishes on the lower half, hence on all of `V`
  intro z₁ hz₁
  have hab : a < b := by
    rw [mem_reProdIm] at hz₁
    exact hz₁.1.1.trans hz₁.1.2
  obtain ⟨z₀, hz₀re, hz₀im⟩ : ∃ z₀ : ℂ, z₀.re = (a + b) / 2 ∧ z₀.im = -(c / 2) :=
    ⟨⟨(a + b) / 2, -(c / 2)⟩, rfl, rfl⟩
  have hz₀V : z₀ ∈ Ioo a b ×ℂ Ioo (-c) c := by
    rw [mem_reProdIm, hz₀re, hz₀im]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hz₀ev : (fun z : ℂ => if 0 ≤ z.im then F z - P.eval z else 0) =ᶠ[𝓝 z₀] 0 := by
    have him : z₀.im < 0 := by rw [hz₀im]; linarith
    filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show z₀ ∈ im ⁻¹' Iio 0 from him)] with p hp
    have hp' : p.im < 0 := hp
    simp [not_le.mpr hp']
  have hzero := (hdiff.analyticOnNhd hVo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_reProdIm (convex_Ioo a b) (convex_Ioo (-c) c)).isPreconnected hz₀V hz₀ev
  have htop : ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, G (N + 1) z = P.eval z := by
    intro z hz
    have h0 := hzero (hUV z hz)
    have him : 0 ≤ z.im := by
      rw [mem_reProdIm] at hz
      exact hz.2.1.le
    simp only [if_pos him, Pi.zero_apply] at h0
    rw [← hFG z hz]
    exact sub_eq_zero.mp h0
  -- go down the chain: `G k = P^(j)` when `j + k = N + 1`
  have hstep : ∀ j k, j + k = N + 1 → ∀ z ∈ Ioo a b ×ℂ Ioo 0 c,
      G k z = (derivative^[j] P).eval z := by
    intro j
    induction j with
    | zero =>
      intro k hk z hz
      have hk' : k = N + 1 := by omega
      subst hk'
      simpa using htop z hz
    | succ j ih =>
      intro k hk z hz
      have hev : G (k + 1) =ᶠ[𝓝 z] fun w => (derivative^[j] P).eval w := by
        filter_upwards [hUo.mem_nhds hz] with w hw using ih (k + 1) (by omega) w hw
      have h1 := (Polynomial.hasDerivAt (derivative^[j] P) z).congr_of_eventuallyEq hev
      have h2 := (hG k z hz).unique h1
      rw [h2, Function.iterate_succ_apply']
  rw [hstep (N + 1) 0 (by omega) z₁ hz₁, iterate_derivative_eq_zero (Nat.lt_succ_of_le hP),
    eval_zero]

end B4
end PartPolyEdge

section PartMain

open Complex Set MeasureTheory Filter Topology Polynomial
open scoped ContDiff

namespace B4

lemma mem_line {x y : ℝ} {s t : Set ℝ} (hx : x ∈ s) (hy : y ∈ t) : (x : ℂ) + y * I ∈ s ×ℂ t := by
  rw [mem_reProdIm]
  simpa using And.intro hx hy

lemma full_eq_interval {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℂ) (ψ : ℝ → ℝ)
    (hψ : ∀ x, x ∉ Ioo a b → ψ x = 0) :
    ∫ x, F x * (ψ x : ℂ) = ∫ x in a..b, F x * (ψ x : ℂ) := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  rw [hψ x (fun h => hx (Ioo_subset_Ioc_self h)), ofReal_zero, mul_zero]

/-- **B4: boundary-value uniqueness.** A holomorphic `f` on `(A, B) × (0, c)` with
`‖f z‖ ≤ K (Im z)^(-N)` whose pairings with every smooth compactly supported real test function in
`(A, B)` tend to `0` at the real edge vanishes on the whole rectangle. -/
theorem bv_uniqueness {A B c K : ℝ} {N : ℕ} {f : ℂ → ℂ} (hc : 0 < c) (hK : 0 ≤ K)
    (hf : DifferentiableOn ℂ f (Ioo A B ×ℂ Ioo 0 c))
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖f z‖ ≤ K * z.im ^ (-(N : ℝ)))
    (hlim : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      Tendsto (fun y : ℝ => ∫ x : ℝ, f (x + y * I) * (φ x : ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, f z = 0 := by
  intro z₁ hz₁
  have hAB : A < B := by
    rw [mem_reProdIm] at hz₁
    exact hz₁.1.1.trans hz₁.1.2
  obtain ⟨G, hG0, hGd, hG, A', B', c', hAA', hA'B', hB'B, hc', hc'c, hFc0⟩ :=
    B3bplus.iterated_edge hAB hc hK hf hb
  obtain ⟨F, hFc, hFG⟩ : ∃ F : ℂ → ℂ, ContinuousOn F (Ioo A' B' ×ℂ Ico 0 c') ∧
      ∀ z : ℂ, 0 < z.im → F z = G (N + 1) z :=
    ⟨_, hFc0, fun z hz => if_pos hz⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = A' + (B' - A') / 4 := ⟨_, rfl⟩
  obtain ⟨b, hb2⟩ : ∃ b : ℝ, b = B' - (B' - A') / 4 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = c' / 2 := ⟨_, rfl⟩
  have hab : a < b := by rw [ha, hb2]; linarith
  have hA'a : A' < a := by rw [ha]; linarith
  have hbB' : b < B' := by rw [hb2]; linarith
  have hd0 : 0 < d := by rw [hd]; linarith
  have hdc' : d < c' := by rw [hd]; linarith
  have hsubF : Icc a b ×ℂ Icc 0 d ⊆ Ioo A' B' ×ℂ Ico 0 c' := by
    intro z hz
    rw [mem_reProdIm] at hz ⊢
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  have hsubF' : Ioo a b ×ℂ Ico 0 d ⊆ Ioo A' B' ×ℂ Ico 0 c' := by
    intro z hz
    rw [mem_reProdIm] at hz ⊢
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  have hsubU : ∀ z ∈ Ioo a b ×ℂ Ioo 0 d, z ∈ Ioo A B ×ℂ Ioo 0 c := by
    intro z hz
    rw [mem_reProdIm] at hz ⊢
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  -- the edge value has vanishing (N+1)-st weak derivative on (a, b)
  have hedge : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x, ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ) * F x = 0 := by
    intro φ hφ hφc hsupp
    have hz : ∀ k, ∀ x, x ∉ Ioo a b → iteratedDeriv k φ x = 0 := fun k x hx =>
      iteratedDeriv_eq_zero_of_notMem (fun h => hx (hsupp h)) k
    have hψc : Continuous (fun x => ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) :=
      continuous_ofReal.comp (contDiff_iteratedDeriv hφ (N + 1)).continuous
    have hL := tendsto_line_integral hab.le hd0 (hFc.mono hsubF) hψc
    have hsuppAB : tsupport φ ⊆ Ioo A B :=
      hsupp.trans (Ioo_subset_Ioo (by linarith) (by linarith))
    have h0 := hlim φ hφ hφc hsuppAB
    have heq : (fun y : ℝ => ∫ x : ℝ, f (x + y * I) * (φ x : ℂ)) =ᶠ[𝓝[>] 0]
        fun y : ℝ => (-1 : ℂ) ^ (N + 1) *
          ∫ x in a..b, F (x + y * I) * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT hd0] with y hy
      have hGl : ∀ k, ∀ x ∈ uIcc a b, HasDerivAt (G (k + 1)) (G k (x + y * I)) (x + y * I) := by
        intro k x hx
        rw [uIcc_of_le hab.le] at hx
        exact hG k _ (mem_line (s := Ioo A B) (t := Ioo 0 c)
          ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩)
      have hc0 : ContinuousOn (fun x : ℝ => G 0 (x + y * I)) (uIcc a b) := by
        rw [hG0]
        apply hf.continuousOn.comp
          (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * I).continuousOn
        intro x hx
        rw [uIcc_of_le hab.le] at hx
        exact mem_line (s := Ioo A B) (t := Ioo 0 c)
          ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩
      rw [← hG0, ibp_line hab.le hGl hc0 hφ hsupp (N + 1)]
      congr 1
      refine (full_eq_interval hab.le _ _ (hz (N + 1))).trans ?_
      apply intervalIntegral.integral_congr
      intro x _
      have him : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simpa using hy.1
      simp only [hFG _ him]
    have h1 : Tendsto (fun y : ℝ => ∫ x : ℝ, f (x + y * I) * (φ x : ℂ)) (𝓝[>] 0)
        (𝓝 ((-1 : ℂ) ^ (N + 1) *
          ∫ x in a..b, F (x + (0:ℝ) * I) * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ))) :=
      (hL.const_mul ((-1 : ℂ) ^ (N + 1))).congr' heq.symm
    have h2 := tendsto_nhds_unique h1 h0
    have h3 : ∫ x in a..b, F (x + (0:ℝ) * I) * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (pow_ne_zero _ (by norm_num))
      · exact h
    have h4 : ∫ x : ℝ, F x * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ) = 0 := by
      rw [full_eq_interval hab.le _ _ (hz (N + 1))]
      simpa using h3
    rw [← h4]
    congr 1
    funext x
    exact mul_comm _ _
  -- so the edge value is a polynomial of degree at most N
  obtain ⟨coef, hcoef⟩ := B4a.exists_poly_of_integral_iteratedDeriv_mul_eq_zero
    (A := a) (B := b) (N + 1) (u := fun x : ℝ => F x) (by
      apply hFc.comp continuous_ofReal.continuousOn
      intro x hx
      rw [mem_reProdIm]
      simp only [ofReal_re, ofReal_im]
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, le_rfl, hc'⟩) hedge
  obtain ⟨P, hPdeg, hPeval⟩ : ∃ P : ℂ[X], P.natDegree ≤ N ∧
      ∀ x : ℂ, P.eval x = ∑ i : Fin (N + 1), coef i * x ^ (i : ℕ) :=
    ⟨∑ i : Fin (N + 1), C (coef i) * X ^ (i : ℕ),
      natDegree_sum_le_of_forall_le _ _
        (fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)),
      fun x => by simp [eval_finset_sum]⟩
  -- zero extension and identity theorem on the small rectangle
  have hsmall := zero_of_edge_poly (a := a) (b := b) (c := d) (G := G) (F := F) (P := P)
    hd0 hPdeg (fun k z hz => hG k z (hsubU z hz)) (hFc.mono hsubF')
    (fun z hz => hFG z (by rw [mem_reProdIm] at hz; exact hz.2.1))
    (fun x hx => (hcoef x hx).trans (hPeval _).symm)
  -- identity theorem on the whole rectangle
  have hUo : IsOpen (Ioo A B ×ℂ Ioo 0 c) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hso : IsOpen (Ioo a b ×ℂ Ioo 0 d) := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨z₀, hz₀re, hz₀im⟩ : ∃ z₀ : ℂ, z₀.re = (a + b) / 2 ∧ z₀.im = d / 2 :=
    ⟨⟨(a + b) / 2, d / 2⟩, rfl, rfl⟩
  have hz₀s : z₀ ∈ Ioo a b ×ℂ Ioo 0 d := by
    rw [mem_reProdIm, hz₀re, hz₀im]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hev : f =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hso.mem_nhds hz₀s] with w hw
    rw [← hG0]
    exact hsmall w hw
  exact (hf.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_reProdIm (convex_Ioo A B) (convex_Ioo 0 c)).isPreconnected (hsubU z₀ hz₀s) hev hz₁

end B4

end PartMain

#print axioms B4.bv_uniqueness
