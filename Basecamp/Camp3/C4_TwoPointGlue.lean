import Mathlib
/-! # C4a part 4: uniform bounds for the explicit iterated wedge primitive (camp 3, pure Mathlib)

For an integrand `f a` holomorphic on the open rectangle `(A, B) ×ℂ (0, c)` (lower height 0, where the
boundary values live), the explicit iterated wedge primitive `C4a.iterPrim f z k a` from a base point `z`
inside the rectangle is, on the whole rectangle, a genuine iterated primitive, and every step vanishes at
`z`. Feeding this into the N-fold iteration bound of part 3 gives, for each parameter `a` with edge bound
`‖f a w‖ ≤ K a * (Im w)^(-α₀)`, the bound `K a * Γ_k * (Im w)^(-(α₀ - k))` on shrinking rectangles, with
`Γ_k` depending only on the geometry. Parts 1-3 are repeated unchanged below so the file is self-contained. -/
/-! # C4a (part 2): the parametric wedge primitive on a closed rectangle (camp 3, pure Mathlib)

The integrand of the two-variable boundary-value glue is continuous only on a rectangle, not on all
of `ℂ`. We extend it by composing with the continuous "clamp" retraction of `ℂ` onto the closed
rectangle `R = [A, B] ×ℂ [c, d]`. The wedge path between two points of `R` stays in `R`, so the
wedge integral only sees values on `R`; hence the explicit iterated wedge primitive of the clamped
integrand is (i) jointly strongly measurable in the parameter and the point, (ii) continuous, and
(iii) on the open rectangle a genuine iterated primitive: each step has the previous one as complex
derivative. The first section repeats the measurability lemmas of part 1, the second the
rectangle Morera lemma, so the file is self-contained. -/
open Complex MeasureTheory Function

namespace C4a

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A parametric interval integral `a ↦ ∫ t in u..v, g a t` is strongly measurable in the
parameter when the integrand is jointly strongly measurable. -/
theorem stronglyMeasurable_intervalIntegral_param {g : X → ℝ → E}
    (hg : StronglyMeasurable (uncurry g)) (u v : ℝ) :
    StronglyMeasurable fun a => ∫ t in u..v, g a t := by
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact (hg.integral_prod_right (ν := volume.restrict (Set.uIoc u v))).const_smul _

/-- **Parametric wedge integral.** If `f : X → ℂ → E` is jointly strongly measurable, then for
fixed end points `z w` the wedge integral `wedgeIntegral z w (f a)` is strongly measurable in `a`. -/
theorem stronglyMeasurable_wedgeIntegral_param {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (z w : ℂ) :
    StronglyMeasurable fun a => wedgeIntegral z w (f a) := by
  unfold wedgeIntegral
  have h1 : StronglyMeasurable (uncurry fun a (x : ℝ) => f a (x + z.im * I)) := by
    have hm : Measurable fun p : X × ℝ => (p.1, ((p.2 : ℂ) + z.im * I)) := by fun_prop
    exact hf.comp_measurable hm
  have h2 : StronglyMeasurable (uncurry fun a (y : ℝ) => f a (w.re + y * I)) := by
    have hm : Measurable fun p : X × ℝ => (p.1, ((w.re : ℂ) + (p.2 : ℂ) * I)) := by fun_prop
    exact hf.comp_measurable hm
  exact (stronglyMeasurable_intervalIntegral_param h1 _ _).add
    ((stronglyMeasurable_intervalIntegral_param h2 _ _).const_smul I)

/-- Measurable-function form (for `E` with its Borel structure), as used for `ℂ`-valued
integrands. -/
theorem measurable_wedgeIntegral_param {f : X → ℂ → ℂ}
    (hf : Measurable (uncurry f)) (z w : ℂ) :
    Measurable fun a => wedgeIntegral z w (f a) :=
  (stronglyMeasurable_wedgeIntegral_param hf.stronglyMeasurable z w).measurable

/-- For a globally continuous integrand the wedge integral is continuous in its end point. -/
theorem continuous_wedgeIntegral_right {g : ℂ → E} (hg : Continuous g) (z : ℂ) :
    Continuous fun w => wedgeIntegral z w g := by
  unfold wedgeIntegral
  have h1 : Continuous fun w : ℂ => ∫ x in z.re..w.re, g (x + z.im * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℂ) (x : ℝ) => g (x + z.im * I)) (by fun_prop) continuous_re
  have h2 : Continuous fun w : ℂ => ∫ y in z.im..w.im, g (w.re + y * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (w : ℂ) (y : ℝ) => g (w.re + y * I)) (by fun_prop) continuous_im
  exact h1.add (h2.const_smul I)

/-- **Joint measurability** (Carathéodory): if `f a` is continuous for every `a` and `f` is jointly
strongly measurable, then `(a, w) ↦ wedgeIntegral z w (f a)` is jointly strongly measurable. -/
theorem stronglyMeasurable_wedgeIntegral_joint {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, Continuous (f a)) (z : ℂ) :
    StronglyMeasurable (uncurry fun a w => wedgeIntegral z w (f a)) := by
  have h : StronglyMeasurable (uncurry fun (w : ℂ) (a : X) => wedgeIntegral z w (f a)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun a => continuous_wedgeIntegral_right (hc a) z)
      (fun w => stronglyMeasurable_wedgeIntegral_param hf z w)
  exact h.comp_measurable measurable_swap

/-- The explicit iterated wedge primitive with base point `z`: `P 0 = f`,
`P (k+1) a w = wedgeIntegral z w (P k a)`. Unlike a chosen primitive it is a definite formula. -/
noncomputable def iterPrim (f : X → ℂ → E) (z : ℂ) : ℕ → X → ℂ → E
  | 0 => f
  | k + 1 => fun a w => wedgeIntegral z w (iterPrim f z k a)

/-- Every explicit iterated primitive is jointly strongly measurable in `(a, w)` and continuous
in `w`, provided `f` is jointly strongly measurable and continuous in the point. -/
theorem iterPrim_measurable_continuous {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, Continuous (f a)) (z : ℂ) :
    ∀ k, StronglyMeasurable (uncurry (iterPrim f z k)) ∧ ∀ a, Continuous (iterPrim f z k a) := by
  intro k
  induction k with
  | zero => exact ⟨hf, hc⟩
  | succ k ih =>
    exact ⟨stronglyMeasurable_wedgeIntegral_joint ih.1 ih.2 z,
      fun a => continuous_wedgeIntegral_right (ih.2 a) z⟩

end C4a

section B3bpart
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

end B3b
end B3bpart

section C4a2
open Complex Set MeasureTheory Function

namespace C4a2

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B c d : ℝ}

/-- The continuous retraction of `ℂ` onto the closed rectangle `[A, B] ×ℂ [c, d]`
(clamp the real part to `[A, B]` and the imaginary part to `[c, d]`). -/
noncomputable def clamp (A B c d : ℝ) (w : ℂ) : ℂ :=
  ((max A (min B w.re) : ℝ) : ℂ) + ((max c (min d w.im) : ℝ) : ℂ) * I

@[simp] lemma clamp_re (w : ℂ) : (clamp A B c d w).re = max A (min B w.re) := by simp [clamp]

@[simp] lemma clamp_im (w : ℂ) : (clamp A B c d w).im = max c (min d w.im) := by simp [clamp]

theorem continuous_clamp (A B c d : ℝ) : Continuous (clamp A B c d) := by
  have h1 : Continuous fun w : ℂ => max A (min B w.re) :=
    continuous_const.max (continuous_const.min continuous_re)
  have h2 : Continuous fun w : ℂ => max c (min d w.im) :=
    continuous_const.max (continuous_const.min continuous_im)
  exact (continuous_ofReal.comp h1).add ((continuous_ofReal.comp h2).mul continuous_const)

theorem clamp_mem (hAB : A ≤ B) (hcd : c ≤ d) (w : ℂ) :
    clamp A B c d w ∈ Icc A B ×ℂ Icc c d := by
  rw [mem_reProdIm, clamp_re, clamp_im]
  exact ⟨⟨le_max_left _ _, max_le hAB (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩⟩

theorem clamp_eq {w : ℂ} (hw : w ∈ Icc A B ×ℂ Icc c d) : clamp A B c d w = w := by
  rw [mem_reProdIm] at hw
  apply Complex.ext
  · rw [clamp_re, min_eq_right hw.1.2, max_eq_right hw.1.1]
  · rw [clamp_im, min_eq_right hw.2.2, max_eq_right hw.2.1]

omit [NormedSpace ℂ E] in
/-- A function continuous on the closed rectangle becomes globally continuous after clamping. -/
theorem continuous_comp_clamp {g : ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc A B ×ℂ Icc c d)) : Continuous (g ∘ clamp A B c d) :=
  hg.comp_continuous (continuous_clamp A B c d) (clamp_mem hAB hcd)

lemma mem_aux' {s t : Set ℝ} {x y : ℝ} : (x : ℂ) + y * I ∈ s ×ℂ t ↔ x ∈ s ∧ y ∈ t := by
  simp [mem_reProdIm]

/-- The wedge integral between two points of the closed rectangle only depends on the values of
the integrand on the rectangle. -/
theorem wedgeIntegral_congr_rect {g h : ℂ → E} (hgh : EqOn g h (Icc A B ×ℂ Icc c d)) {z w : ℂ}
    (hz : z ∈ Icc A B ×ℂ Icc c d) (hw : w ∈ Icc A B ×ℂ Icc c d) :
    wedgeIntegral z w g = wedgeIntegral z w h := by
  rw [mem_reProdIm] at hz hw
  unfold wedgeIntegral
  congr 1
  · refine intervalIntegral.integral_congr fun x hx => hgh ?_
    exact mem_aux'.2 ⟨ordConnected_Icc.uIcc_subset hz.1 hw.1 hx, hz.2⟩
  · congr 1
    refine intervalIntegral.integral_congr fun y hy => hgh ?_
    exact mem_aux'.2 ⟨hw.1, ordConnected_Icc.uIcc_subset hz.2 hw.2 hy⟩

theorem wedgeIntegral_eq_clamp {g : ℂ → E} {z w : ℂ}
    (hz : z ∈ Icc A B ×ℂ Icc c d) (hw : w ∈ Icc A B ×ℂ Icc c d) :
    wedgeIntegral z w g = wedgeIntegral z w (g ∘ clamp A B c d) :=
  wedgeIntegral_congr_rect (fun q hq => by simp only [comp_apply, clamp_eq hq]) hz hw

/-- **Continuity on the closed rectangle**: for an integrand continuous on `R` and a base point
in `R`, the wedge integral is continuous in its end point on `R`. -/
theorem continuousOn_wedgeIntegral_right {g : ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc A B ×ℂ Icc c d)) {z : ℂ} (hz : z ∈ Icc A B ×ℂ Icc c d) :
    ContinuousOn (fun w => wedgeIntegral z w g) (Icc A B ×ℂ Icc c d) :=
  (C4a.continuous_wedgeIntegral_right (continuous_comp_clamp hAB hcd hg) z).continuousOn.congr
    fun _ hw => wedgeIntegral_eq_clamp hz hw

omit [MeasurableSpace X] in
/-- The clamped integrand agrees with the original one on the closed rectangle. -/
theorem iterPrim_clamp_zero_eqOn (f : X → ℂ → E) (z : ℂ) (a : X) :
    EqOn (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z 0 a) (f a) (Icc A B ×ℂ Icc c d) :=
  fun w hw => by simp only [C4a.iterPrim, clamp_eq hw]

omit [MeasurableSpace X] in
/-- The clamped iterated primitive obeys the wedge recursion (by definition). Together with
`wedgeIntegral_congr_rect`, for `z, w ∈ R` each step only depends on the previous one on `R`. -/
theorem iterPrim_clamp_succ (f : X → ℂ → E) {z w : ℂ} (k : ℕ) (a : X) :
    C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a w =
      wedgeIntegral z w (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a) := rfl

/-- **Measurability and continuity, rectangle version.** If `f` is jointly strongly measurable and
each `f a` is continuous on the closed rectangle `R`, every iterated wedge primitive of the clamped
integrand is jointly strongly measurable in `(a, w)` and continuous in `w` on all of `ℂ`. -/
theorem iterPrim_clamp_measurable_continuous {f : X → ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, ContinuousOn (f a) (Icc A B ×ℂ Icc c d))
    (z : ℂ) (k : ℕ) :
    StronglyMeasurable (uncurry (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k)) ∧
      ∀ a, Continuous (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a) := by
  have hm : Measurable fun p : X × ℂ => (p.1, clamp A B c d p.2) :=
    measurable_fst.prodMk ((continuous_clamp A B c d).measurable.comp measurable_snd)
  have hf' : StronglyMeasurable (uncurry fun a w => f a (clamp A B c d w)) :=
    hf.comp_measurable hm
  exact C4a.iterPrim_measurable_continuous hf'
    (fun a => continuous_comp_clamp hAB hcd (hc a)) z k

omit [MeasurableSpace X] in
/-- **Iterated primitive on the open rectangle.** If `f a` is holomorphic on the open rectangle
`U = (A, B) ×ℂ (c, d)` and the base point lies in `U`, then on `U` every step of the clamped
iterated wedge primitive is holomorphic and is the complex derivative of the next step. -/
theorem iterPrim_clamp_hasDerivAt [CompleteSpace E] {f : X → ℂ → E} {z : ℂ} {a : X}
    (hf : DifferentiableOn ℂ (f a) (Ioo A B ×ℂ Ioo c d)) (hz : z ∈ Ioo A B ×ℂ Ioo c d) (k : ℕ) :
    DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a)
        (Ioo A B ×ℂ Ioo c d) ∧
      ∀ w ∈ Ioo A B ×ℂ Ioo c d,
        HasDerivAt (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a)
          (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a w) w := by
  have hU : IsOpen (Ioo A B ×ℂ Ioo c d) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hsub : Ioo A B ×ℂ Ioo c d ⊆ Icc A B ×ℂ Icc c d := by
    intro q hq
    rw [mem_reProdIm] at hq ⊢
    exact ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  have hderiv : ∀ g : ℂ → E, DifferentiableOn ℂ g (Ioo A B ×ℂ Ioo c d) →
      ∀ w ∈ Ioo A B ×ℂ Ioo c d, HasDerivAt (fun w => wedgeIntegral z w g) (g w) w :=
    fun g hg w hw => B3b.hasDerivAt_wedgeIntegral ordConnected_Ioo ordConnected_Ioo hU
      hg.continuousOn hg.isConservativeOn hz hw
  have h0 : DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z 0 a)
      (Ioo A B ×ℂ Ioo c d) :=
    hf.congr fun w hw => iterPrim_clamp_zero_eqOn f z a (hsub hw)
  induction k with
  | zero => exact ⟨h0, hderiv _ h0⟩
  | succ k ih =>
    have hd : DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a)
        (Ioo A B ×ℂ Ioo c d) :=
      fun w hw => (ih.2 w hw).differentiableAt.differentiableWithinAt
    exact ⟨hd, hderiv _ hd⟩

end C4a2
end C4a2

#print axioms C4a2.continuous_clamp
#print axioms C4a2.wedgeIntegral_congr_rect
#print axioms C4a2.continuousOn_wedgeIntegral_right
#print axioms C4a2.iterPrim_clamp_measurable_continuous
#print axioms C4a2.iterPrim_clamp_hasDerivAt

section C4a3part
/-! # C4a part 3: step bound with a constant linear in the edge constant (camp 3, pure Mathlib)

For a primitive `G` of `g` on `Ioo A B ×ℂ Ioo 0 c` with `‖g z‖ ≤ K * (Im z)^(-α)` (α > 1) and `G` vanishing at
one base point `x₀ + c' i` on the top line, we get `‖G (x + y i)‖ ≤ K * Γ * y^(-(α-1))` on `Icc A' B' × (0, c']`,
where `Γ` depends only on the geometry `(A', B', c', α)` and NOT on `g`. Applied for each parameter `a` with an
edge constant `K a`, the bound for the primitive is `K a * Γ` with one common `Γ`: the uniformity in the
parameter is inherited from the hypothesis. The basic lemmas (vertical FTC, rpow integral bound) are copied from
the B3b+ file unchanged. The strip form `step_bound_strip` and the N-fold iteration `iterate_bound` (one
common base point, shrinking rectangles, exponent dropping by one per step) keep the constant linear in `K`. -/
open Complex Set MeasureTheory intervalIntegral

namespace C4a3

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

/-- Horizontal FTC bound on the top line: if `G (x₀ + c' i) = 0` then
`‖G (x + c' i)‖ ≤ K * c'^(-α) * |x - x₀|`. -/
theorem norm_top_le {A B c x₀ x c' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hx₀ : x₀ ∈ Ioo A B) (hx : x ∈ Ioo A B) (hc' : c' ∈ Ioo 0 c)
    (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ‖G (x + c' * I)‖ ≤ K * c' ^ (-α) * |x - x₀| := by
  have hsub : uIcc x₀ x ⊆ Ioo A B := ordConnected_Ioo.uIcc_subset hx₀ hx
  have hderiv : ∀ s ∈ uIcc x₀ x,
      HasDerivAt (fun r : ℝ => G (r + c' * I)) (g (s + c' * I)) s := by
    intro s hs
    have h1 : HasDerivAt (fun w : ℂ => w + c' * I) 1 (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).add_const ((c' : ℂ) * I)
    have h2 := (hG _ (mem_rect (hsub hs) hc')).comp (s : ℂ) h1
    simpa using h2.comp_ofReal
  have hint : IntervalIntegrable (fun s : ℝ => g (s + c' * I)) volume x₀ x := by
    apply ContinuousOn.intervalIntegrable
    exact hgc.comp (by fun_prop) (fun s hs => mem_rect (hsub hs) hc')
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hG0, sub_zero] at key
  rw [← key]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have hs' : s ∈ uIcc x₀ x := uIoc_subset_uIcc hs
  simpa using hb _ (mem_rect (hsub hs') hc')

/-- **Step bound with explicit constant** (α > 1): given a bound `M` on the top line `Im = c'`, the primitive
satisfies `‖G (x + y i)‖ ≤ (M * c'^(α-1) + K/(α-1)) * y^(-(α-1))` on `Icc A' B' × (0, c']`. -/
theorem step_bound_explicit {A B c A' B' c' α K M : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α))
    (htop : ∀ x ∈ Icc A' B', ‖G (x + c' * I)‖ ≤ M) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c',
      ‖G (x + y * I)‖ ≤ (M * c' ^ (α - 1) + K / (α - 1)) * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro x hx y hy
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
  have hGc : ‖G (x + c' * I)‖ ≤ M := htop x hx
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ M + K * (P / (α - 1)) := add_le_add hGc (hint.trans (mul_le_mul_of_nonneg_left hrp hK))
    _ ≤ M * (c' ^ (α - 1) * P) + K * (P / (α - 1)) := by
        gcongr; exact le_mul_of_one_le_right hM hP1
    _ = (M * c' ^ (α - 1) + K / (α - 1)) * P := by ring

/-- The geometric constant `Γ = (B' - A') / c' + 1/(α - 1)`; it does not depend on `g`. -/
noncomputable def gam (A' B' c' α : ℝ) : ℝ := (B' - A') / c' + 1 / (α - 1)

/-- **Step bound linear in K** (α > 1): if the primitive vanishes at a base point `x₀ + c' i` with
`x₀ ∈ Icc A' B'`, then `‖G (x + y i)‖ ≤ K * gam A' B' c' α * y^(-(α-1))` on `Icc A' B' × (0, c']`. -/
theorem step_bound_linear {A B c A' B' c' α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c',
      ‖G (x + y * I)‖ ≤ K * gam A' B' c' α * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set M := K * c' ^ (-α) * (B' - A') with hMdef
  have hAB' : 0 ≤ B' - A' := by linarith [hx₀.1, hx₀.2]
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)) hAB'
  have htop : ∀ x ∈ Icc A' B', ‖G (x + c' * I)‖ ≤ M := by
    intro x hx
    refine (norm_top_le hG hgc (hxR x₀ hx₀) (hxR x hx) hc' hG0 hb).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _))
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have h := step_bound_explicit hG hgc hA hB hc' hα hK hM hb htop
  intro x hx y hy
  refine (h x hx y hy).trans (le_of_eq ?_)
  have hce : c' ^ (-α) * c' ^ (α - 1) = c'⁻¹ := by
    rw [← Real.rpow_add hc'.1, show -α + (α - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  have hMc : M * c' ^ (α - 1) = K * ((B' - A') / c') := by
    rw [hMdef, show K * c' ^ (-α) * (B' - A') * c' ^ (α - 1) = K * (B' - A') * (c' ^ (-α) * c' ^ (α - 1)) by ring,
      hce]
    ring
  rw [hMc, gam]
  ring

/-- Above the base line (`c' ≤ y ≤ c₂ < c`): `‖G (x + y i)‖ ≤ K * c'^(-α) * ((B' - A') + (c₂ - c'))`. -/
theorem norm_upper_le {A B c A' B' c' c₂ α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hc₂ : c₂ < c) (hα : 1 < α) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Icc c' c₂,
      ‖G (x + y * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro x hx y hy
  have hy' : y ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 hy.1, lt_of_le_of_lt hy.2 hc₂⟩
  have hftc := vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hKc : 0 ≤ K * c' ^ (-α) := mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)
  have htop : ‖G (x + c' * I)‖ ≤ K * c' ^ (-α) * (B' - A') := by
    refine (norm_top_le hG hgc (hxR x₀ hx₀) (hxR x hx) hc' hG0 hb).trans ?_
    apply mul_le_mul_of_nonneg_left _ hKc
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * c' ^ (-α) * |c' - y| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht1 : t ∈ uIcc y c' := uIoc_subset_uIcc ht
    rw [uIcc_of_ge hy.1] at ht1
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 ht1.1, lt_of_le_of_lt (ht1.2.trans hy.2) hc₂⟩
    have h1 := hb _ (mem_rect (hxR x hx) ht')
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact Real.rpow_le_rpow_of_nonpos hc'.1 ht1.1 (by linarith)
  have hcy : |c' - y| ≤ c₂ - c' := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ K * c' ^ (-α) * (B' - A') + K * c' ^ (-α) * (c₂ - c') :=
        add_le_add htop (hint.trans (mul_le_mul_of_nonneg_left hcy hKc))
    _ = K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by ring

/-- Geometric constant for the whole strip `(0, c₂]`. -/
noncomputable def gam2 (A' B' c' c₂ α : ℝ) : ℝ :=
  gam A' B' c' α + c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1)

/-- **Step bound linear in K on the whole strip** (α > 1, base point `x₀ + c' i`, `c' ≤ c₂ < c`):
`‖G (x + y i)‖ ≤ K * gam2 A' B' c' c₂ α * y^(-(α-1))` for `x ∈ Icc A' B'`, `y ∈ (0, c₂]`. This is the form
that can be iterated with one fixed base point. -/
theorem step_bound_strip {A B c A' B' c' c₂ α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hcc : c' ≤ c₂) (hc₂ : c₂ < c) (hα : 1 < α)
    (hK : 0 ≤ K) (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c₂,
      ‖G (x + y * I)‖ ≤ K * gam2 A' B' c' c₂ α * y ^ (-(α - 1)) := by
  intro x hx y hy
  have hP : 0 ≤ y ^ (-(α - 1)) := Real.rpow_nonneg hy.1.le _
  have hAB' : 0 ≤ B' - A' := by linarith [hx₀.1, hx₀.2]
  have hE : 0 ≤ c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hc'.1.le _) (by linarith))
      (Real.rpow_nonneg (hc'.1.le.trans hcc) _)
  have hgam : 0 ≤ gam A' B' c' α := by
    unfold gam
    exact add_nonneg (div_nonneg hAB' hc'.1.le) (div_nonneg zero_le_one (by linarith))
  rcases le_or_gt y c' with hyc | hyc
  · refine (step_bound_linear hG hgc hA hB hc' hα hK hx₀ hG0 hb x hx y ⟨hy.1, hyc⟩).trans ?_
    unfold gam2
    apply mul_le_mul_of_nonneg_right _ hP
    apply mul_le_mul_of_nonneg_left _ hK
    linarith
  · have hu := norm_upper_le hG hgc hA hB hc' hc₂ hα hK hx₀ hG0 hb x hx y ⟨hyc.le, hy.2⟩
    have hc₂0 : 0 < c₂ := lt_of_lt_of_le hc'.1 hcc
    have hP1 : 1 ≤ c₂ ^ (α - 1) * y ^ (-(α - 1)) := by
      have h1 : c₂ ^ (-(α - 1)) ≤ y ^ (-(α - 1)) := Real.rpow_le_rpow_of_nonpos hy.1 hy.2 (by linarith)
      have h2 : c₂ ^ (α - 1) * c₂ ^ (-(α - 1)) = 1 := by
        rw [Real.rpow_neg hc₂0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc₂0 _).ne']
      calc (1 : ℝ) = c₂ ^ (α - 1) * c₂ ^ (-(α - 1)) := h2.symm
        _ ≤ c₂ ^ (α - 1) * y ^ (-(α - 1)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc₂0.le _)
    have hQ : 0 ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) :=
      mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)) (by linarith)
    calc ‖G (x + y * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := hu
      _ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) * (c₂ ^ (α - 1) * y ^ (-(α - 1))) :=
          le_mul_of_one_le_right hQ hP1
      _ = K * (c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1)) * y ^ (-(α - 1)) := by ring
      _ ≤ K * gam2 A' B' c' c₂ α * y ^ (-(α - 1)) := by
          unfold gam2
          apply mul_le_mul_of_nonneg_right _ hP
          apply mul_le_mul_of_nonneg_left _ hK
          linarith

lemma gam2_nonneg {A' B' c' c₂ α : ℝ} (hAB : A' ≤ B') (hc' : 0 < c') (hcc : c' ≤ c₂) (hα : 1 < α) :
    0 ≤ gam2 A' B' c' c₂ α := by
  unfold gam2 gam
  have h1 : 0 ≤ (B' - A') / c' := div_nonneg (by linarith) hc'.le
  have h2 : 0 ≤ 1 / (α - 1) := div_nonneg zero_le_one (by linarith)
  have h3 : 0 ≤ c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hc'.le _) (by linarith))
      (Real.rpow_nonneg (hc'.le.trans hcc) _)
  linarith

/-- **N-fold iteration with one base point.** `G (k+1)` is a primitive of `G k` on the rectangle
`Ioo (A k) (B k) ×ℂ Ioo 0 (c k)` (rectangles shrink with `k`, all heights stay above `c'`), every `G (k+1)`
vanishes at the common base point `x₀ + c' i`, and `‖G 0 z‖ ≤ K * (Im z)^(-α₀)` with `α₀ - k > 1` for `k < N`.
Then for `k ≤ N`, `‖G k z‖ ≤ K * Π_{j<k} gam2_j * (Im z)^(-(α₀ - k))` on the `k`-th rectangle. The product
depends only on the geometry, so the bound is linear in `K` (uniform in any parameter on which only `K` depends). -/
theorem iterate_bound {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ K : ℝ} {G : ℕ → ℂ → ℂ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hK : 0 ≤ K)
    (hG : ∀ k < N, ∀ z ∈ Ioo (A k) (B k) ×ℂ Ioo 0 (c k), HasDerivAt (G (k + 1)) (G k z) z)
    (hG0c : ContinuousOn (G 0) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hz : ∀ k, G (k + 1) (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖G 0 z‖ ≤ K * z.im ^ (-α₀)) :
    ∀ k ≤ N, ContinuousOn (G k) (Ioo (A k) (B k) ×ℂ Ioo 0 (c k)) ∧
      ∀ z ∈ Ioo (A k) (B k) ×ℂ Ioo 0 (c k),
        ‖G k z‖ ≤ K * (∏ j ∈ Finset.range k, gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
          * z.im ^ (-(α₀ - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨hG0c, ?_⟩
    intro z hz
    simpa using hb z hz
  | succ k ih =>
    intro hk
    have hkN : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hcont, hbd⟩ := ih hkN.le
    have hsub : Ioo (A (k + 1)) (B (k + 1)) ×ℂ Ioo 0 (c (k + 1)) ⊆ Ioo (A k) (B k) ×ℂ Ioo 0 (c k) := by
      intro z hz
      rw [mem_reProdIm] at hz ⊢
      exact ⟨⟨(hA k).trans hz.1.1, hz.1.2.trans (hB k)⟩, ⟨hz.2.1, hz.2.2.trans (hc k)⟩⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hG k hkN z (hsub hz)).continuousAt.continuousWithinAt
    · have hP : 0 ≤ ∏ j ∈ Finset.range k, gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j) := by
        apply Finset.prod_nonneg
        intro j hj
        have hjN : j < N := (Finset.mem_range.mp hj).trans hkN
        exact gam2_nonneg ((hx₀ (j + 1)).1.le.trans (hx₀ (j + 1)).2.le) hc'0 (hc' (j + 1)).le (hα j hjN)
      have hst := step_bound_strip (G := G (k + 1)) (g := G k) (hG k hkN) hcont (hA k) (hB k)
        ⟨hc'0, hc' k⟩ (hc' (k + 1)).le (hc k) (hα k hkN) (mul_nonneg hK hP)
        ⟨(hx₀ (k + 1)).1.le, (hx₀ (k + 1)).2.le⟩ (hz k) hbd
      intro z hz
      rw [mem_reProdIm] at hz
      have h := hst z.re ⟨hz.1.1.le, hz.1.2.le⟩ z.im ⟨hz.2.1, hz.2.2.le⟩
      rw [re_add_im] at h
      rw [Finset.prod_range_succ]
      have he : -(α₀ - ((k + 1 : ℕ) : ℝ)) = -(α₀ - (k : ℝ) - 1) := by push_cast; ring
      rw [he]
      refine h.trans (le_of_eq ?_)
      ring

end C4a3

end C4a3part

section C4a4part
open Complex Set

namespace C4a4

variable {X : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every step of the explicit iterated wedge primitive vanishes at its base point. -/
theorem iterPrim_base_eq_zero (f : X → ℂ → E) (z : ℂ) (k : ℕ) (a : X) :
    C4a.iterPrim f z (k + 1) a z = 0 := by
  simp [C4a.iterPrim, wedgeIntegral]

/-- **Iterated primitive on an open rectangle, no clamp.** If `f a` is holomorphic on the open
rectangle `(A, B) ×ℂ (c₀, c)` and the base point lies in it, every step of the explicit iterated wedge
primitive is holomorphic there and is the complex derivative of the next step. -/
theorem iterPrim_hasDerivAt_open [CompleteSpace E] {A B c₀ c : ℝ} {f : X → ℂ → E} {z : ℂ} {a : X}
    (hf : DifferentiableOn ℂ (f a) (Ioo A B ×ℂ Ioo c₀ c)) (hz : z ∈ Ioo A B ×ℂ Ioo c₀ c) (k : ℕ) :
    DifferentiableOn ℂ (C4a.iterPrim f z k a) (Ioo A B ×ℂ Ioo c₀ c) ∧
      ∀ w ∈ Ioo A B ×ℂ Ioo c₀ c,
        HasDerivAt (C4a.iterPrim f z (k + 1) a) (C4a.iterPrim f z k a w) w := by
  have hU : IsOpen (Ioo A B ×ℂ Ioo c₀ c) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hderiv : ∀ g : ℂ → E, DifferentiableOn ℂ g (Ioo A B ×ℂ Ioo c₀ c) →
      ∀ w ∈ Ioo A B ×ℂ Ioo c₀ c, HasDerivAt (fun w => wedgeIntegral z w g) (g w) w :=
    fun g hg w hw => B3b.hasDerivAt_wedgeIntegral ordConnected_Ioo ordConnected_Ioo hU
      hg.continuousOn hg.isConservativeOn hz hw
  have h0 : DifferentiableOn ℂ (C4a.iterPrim f z 0 a) (Ioo A B ×ℂ Ioo c₀ c) := hf
  induction k with
  | zero => exact ⟨h0, hderiv _ h0⟩
  | succ k ih =>
    have hd : DifferentiableOn ℂ (C4a.iterPrim f z (k + 1) a) (Ioo A B ×ℂ Ioo c₀ c) :=
      fun w hw => (ih.2 w hw).differentiableAt.differentiableWithinAt
    exact ⟨hd, hderiv _ hd⟩

/-- **Uniform bound for the explicit iterated primitive.** Base point `x₀ + c' i`; rectangles
`(A k, B k) ×ℂ (0, c k)` shrinking with `k`, all heights above `c'`; `f a` holomorphic on the 0-th one with
`‖f a w‖ ≤ K a * (Im w)^(-α₀)` and `α₀ - k > 1` for `k < N`. Then for `k ≤ N` on the `k`-th rectangle,
`‖iterPrim f (x₀ + c' i) k a w‖ ≤ K a * Γ_k * (Im w)^(-(α₀ - k))` with `Γ_k` independent of `a` and `f`. -/
theorem iterPrim_bound {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ} (a : X)
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hK : 0 ≤ K a)
    (hf : DifferentiableOn ℂ (f a) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f a w‖ ≤ K a * w.im ^ (-α₀)) :
    ∀ k ≤ N, ∀ w ∈ Ioo (A k) (B k) ×ℂ Ioo 0 (c k),
      ‖C4a.iterPrim f ((x₀ : ℂ) + c' * I) k a w‖ ≤
        K a * (∏ j ∈ Finset.range k, C4a3.gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
          * w.im ^ (-(α₀ - k)) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hsub : ∀ k, Ioo (A k) (B k) ×ℂ Ioo 0 (c k) ⊆ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) := by
    intro k w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨(hAm (Nat.zero_le k)).trans_lt hw.1.1, hw.1.2.trans_le (hBm (Nat.zero_le k))⟩,
      ⟨hw.2.1, hw.2.2.trans_le (hcm (Nat.zero_le k))⟩⟩
  have hG0c : ContinuousOn (C4a.iterPrim f ((x₀ : ℂ) + c' * I) 0 a)
      (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)) := hf.continuousOn
  have hb0 : ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0),
      ‖C4a.iterPrim f ((x₀ : ℂ) + c' * I) 0 a w‖ ≤ K a * w.im ^ (-α₀) := hb
  intro k hk
  exact (C4a3.iterate_bound (G := fun k => C4a.iterPrim f ((x₀ : ℂ) + c' * I) k a)
    hA hB hc hc'0 hc' hx₀ hα hK
    (fun j _ w hw => (iterPrim_hasDerivAt_open hf hz0 j).2 w (hsub j hw)) hG0c
    (fun j => iterPrim_base_eq_zero f _ j a) hb0 k hk).2

end C4a4
end C4a4part

#print axioms C4a3.iterate_bound
#print axioms C4a4.iterPrim_base_eq_zero
#print axioms C4a4.iterPrim_hasDerivAt_open
#print axioms C4a4.iterPrim_bound
