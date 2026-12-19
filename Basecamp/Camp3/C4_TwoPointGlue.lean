import Mathlib

/-! # C4e6: measurability for parameter-dependent tests (camp 3, pure Mathlib)

Discharges the measurability hypothesis of the parameter-dependent adapter `C4e5.tendsto_iterPrim_ibp_dep`:
if the integrand family is jointly strongly measurable and the `(N+1)`-st derivative of the test is jointly
measurable in (parameter, point), the edge line integrals are strongly measurable in the parameter.
Earlier parts are repeated unchanged below so the file is self-contained. -/

/-! # C4e5: the C4a → C4e3 adapter for parameter-dependent tests (camp 3, pure Mathlib)

The iterated-primitive edge limit of C4ad, now for a smooth test `Φ p` that may depend on the parameter
(needed for tensor tests written in shear coordinates). The file repeats, unchanged, the C4am file and the
C4e3 section, then adds section C4e5. -/
/-! # C4adm: the parametric edge limit with the measurability hypothesis discharged (camp 3, pure Mathlib)

Combines the C4a → C4b adapter `C4ad.tendsto_iterPrim_ibp` with the measurability lemmas of C4m: if the
integrand family is jointly strongly measurable and the weight is a.e.-strongly measurable, the measurability
hypothesis of the adapter holds. Earlier parts are repeated unchanged below so the file is self-contained. -/
/-! # C4 adapter: the explicit iterated primitive feeds the parametric edge limit (camp 3, pure Mathlib)

For a parameter family `f p` of integrands holomorphic on a rectangle above the real axis, with edge
bounds `‖f p w‖ ≤ K p (Im w)^(-α₀)`, the edge-extended `(N+1)`-st explicit iterated primitive satisfies all
hypotheses of the parametric integration-by-parts edge limit: it is an iterated primitive, continuous up
to the edge, and bounded by `K p` times a geometric constant. Hence, when `‖ψ‖ · K` is integrable, the
weighted pairings `∫ ψ p ∫ f p (x + iy) φ(x) dx` converge as `y → 0+` to `(-1)^(N+1)` times the weighted
edge pairing of the extension against `φ^(N+1)`. Measurability in the parameter is assumed explicitly.
The preceding parts are repeated unchanged below so the file is self-contained. -/
/-! # C4a part 6: an edge bound linear in the parameter constant (camp 3, pure Mathlib)

The edge-extended `(N+1)`-st explicit iterated primitive of part 5 is bounded on the closed-in-`x`
rectangle `[A', B'] ×ℂ [0, h)` by `K a * Γ`, where `Γ` depends only on the geometry and the exponent.
This is the dominating bound needed for dominated convergence under the parameter integral.
Parts 1-5 are repeated unchanged below so the file is self-contained. -/
/-! # C4a part 5: the explicit iterated primitive extends continuously to the edge (camp 3, pure Mathlib)

After `N` steps of the explicit iterated wedge primitive the edge exponent has dropped below 1 (part 4).
One more primitive is then continuous up to `Im = 0`: on the rectangle `(A N, B N) ×ℂ [0, h)` the function
equal to the `(N+1)`-st step above the edge and to `G(x + i h) - i ∫_0^h g(x + i t) dt` on the edge is
continuous. This uses the edge-continuity lemma of B3b+, which is repeated below together with parts 1-4,
so the file is self-contained. -/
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

/-- On a closed rectangle containing the base point, the unclamped explicit iterated primitive agrees
with the clamped one of part 2 (the wedge paths stay in the rectangle). -/
theorem iterPrim_eqOn_clamp {A B c d : ℝ} (f : X → ℂ → E) {z : ℂ} (hz : z ∈ Icc A B ×ℂ Icc c d)
    (a : X) (k : ℕ) :
    EqOn (C4a.iterPrim f z k a) (C4a.iterPrim (fun a w => f a (C4a2.clamp A B c d w)) z k a)
      (Icc A B ×ℂ Icc c d) := by
  induction k with
  | zero => intro w hw; simp only [C4a.iterPrim, C4a2.clamp_eq hw]
  | succ k ih => intro w hw; exact C4a2.wedgeIntegral_congr_rect ih hz hw

/-- **Joint measurability on closed sub-rectangles.** If `f` is jointly strongly measurable and each
`f a` is continuous on a closed rectangle `R` containing the base point, the unclamped iterated primitive
coincides on `X × R` with a jointly strongly measurable function. -/
theorem iterPrim_measurable_on_rect [MeasurableSpace X] {A B c d : ℝ} {f : X → ℂ → E}
    (hAB : A ≤ B) (hcd : c ≤ d) (hf : StronglyMeasurable (Function.uncurry f))
    (hc : ∀ a, ContinuousOn (f a) (Icc A B ×ℂ Icc c d)) {z : ℂ} (hz : z ∈ Icc A B ×ℂ Icc c d)
    (k : ℕ) :
    ∃ F : X × ℂ → E, StronglyMeasurable F ∧
      ∀ a, ∀ w ∈ Icc A B ×ℂ Icc c d, F (a, w) = C4a.iterPrim f z k a w :=
  ⟨_, (C4a2.iterPrim_clamp_measurable_continuous hAB hcd hf hc z k).1,
    fun a w hw => (iterPrim_eqOn_clamp f hz a k hw).symm⟩

end C4a4
end C4a4part

section B3bpluspart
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

end B3bplus
end B3bpluspart

section C4a5part
open Complex Set MeasureTheory intervalIntegral

namespace C4a5

variable {X : Type*}

/-- **Edge continuity of the explicit iterated primitive.** Same hypotheses as `C4a4.iterPrim_bound`,
and in addition the exponent left after `N` steps is below 1 (`α₀ - N < 1`). Then for every cut height
`h ∈ (0, c N)` the `(N+1)`-st step, extended to the edge `Im = 0` by the vertical integral of the `N`-th
step, is continuous on `(A N, B N) ×ℂ [0, h)`. -/
theorem iterPrim_edge_continuousOn {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h : ℝ} {f : X → ℂ → ℂ}
    {K : X → ℝ} (a : X)
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN : α₀ - (N : ℝ) < 1) (hK : 0 ≤ K a)
    (hf : DifferentiableOn ℂ (f a) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f a w‖ ≤ K a * w.im ^ (-α₀))
    (hh : h ∈ Ioo 0 (c N)) :
    ContinuousOn (fun w : ℂ => if 0 < w.im then C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a w
      else C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a (w.re + h * I)
        - I * ∫ t in (0:ℝ)..h, C4a.iterPrim f ((x₀ : ℂ) + c' * I) N a (w.re + t * I))
      (Ioo (A N) (B N) ×ℂ Ico 0 h) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hsub : Ioo (A N) (B N) ×ℂ Ioo 0 (c N) ⊆ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨(hAm (Nat.zero_le N)).trans_lt hw.1.1, hw.1.2.trans_le (hBm (Nat.zero_le N))⟩,
      ⟨hw.2.1, hw.2.2.trans_le (hcm (Nat.zero_le N))⟩⟩
  have hD := C4a4.iterPrim_hasDerivAt_open hf hz0 N
  exact B3bplus.edge_continuousOn (α := α₀ - (N : ℝ))
    (K := K a * ∏ j ∈ Finset.range N, C4a3.gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
    (fun w hw => hD.2 w (hsub hw)) ((hD.1.mono hsub).continuousOn) hh hαN
    (fun w hw => C4a4.iterPrim_bound a hA hB hc hc'0 hc' hx₀ hα hK hf hb N le_rfl w hw)

end C4a5
end C4a5part

section C4a6part
open Complex Set MeasureTheory intervalIntegral

namespace C4a6

variable {X : Type*}

/-- Top-line bound for heights `y ∈ [c', c₂]`, only `0 ≤ α` needed (the exponent may be below 1). -/
theorem norm_upper_le' {A B c A' B' c' c₂ α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hc₂ : c₂ < c) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Icc c' c₂,
      ‖G (x + y * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro x hx y hy
  have hy' : y ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 hy.1, lt_of_le_of_lt hy.2 hc₂⟩
  have hftc := C4a3.vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hKc : 0 ≤ K * c' ^ (-α) := mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)
  have htop : ‖G (x + c' * I)‖ ≤ K * c' ^ (-α) * (B' - A') := by
    refine (C4a3.norm_top_le hG hgc (hxR x₀ hx₀) (hxR x hx) hc' hG0 hb).trans ?_
    apply mul_le_mul_of_nonneg_left _ hKc
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * c' ^ (-α) * |c' - y| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht1 : t ∈ uIcc y c' := uIoc_subset_uIcc ht
    rw [uIcc_of_ge hy.1] at ht1
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 ht1.1, lt_of_le_of_lt (ht1.2.trans hy.2) hc₂⟩
    have h1 := hb _ (C4a3.mem_rect (hxR x hx) ht')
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

/-- α < 1: the vertical integral from height `y > 0` up to `h` is bounded uniformly in `y`. -/
theorem norm_vert_le {A B c x y h α K : ℝ} {g : ℂ → ℂ} (hx : x ∈ Ioo A B) (hy : 0 < y)
    (hyh : y ≤ h) (hh : h < c) (hα : α < 1) (hK : 0 ≤ K)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ‖∫ t in y..h, g (x + t * I)‖ ≤ K * (h ^ (1 - α) / (1 - α)) := by
  have hle : ‖∫ t in y..h, g (x + t * I)‖ ≤ ∫ t in y..h, K * t ^ (-α) := by
    refine norm_integral_le_of_norm_le hyh (Filter.Eventually.of_forall fun t ht => ?_) ?_
    · have ht' : t ∈ Ioo 0 c := ⟨hy.trans ht.1, lt_of_le_of_lt ht.2 hh⟩
      simpa using hb _ (C4a3.mem_rect hx ht')
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))] at hle
  have e1 : -α + 1 = 1 - α := by ring
  rw [e1] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hK)
  have h1 : 0 ≤ y ^ (1 - α) := Real.rpow_nonneg hy.le _
  have h2 : 0 < 1 - α := by linarith
  exact div_le_div_of_nonneg_right (by linarith) h2.le

/-- **Edge bound, generic form.** `G` is a primitive of `g` on `(A, B) ×ℂ (0, c)`, vanishing at the base
point `x₀ + c' i`, and `‖g‖ ≤ K (Im)^(-α)` with `0 ≤ α < 1`. Then the edge extension of `G` (vertical
integral from the cut height `h`) is bounded by `K` times a geometric constant on `[A', B'] ×ℂ [0, h)`. -/
theorem edge_bound {A B c A' B' c' h α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hch : c' ≤ h) (hh : h < c)
    (hα0 : 0 ≤ α) (hα : α < 1) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ w ∈ Icc A' B' ×ℂ Ico 0 h,
      ‖(if 0 < w.im then G w else G (w.re + h * I) - I * ∫ t in (0:ℝ)..h, g (w.re + t * I))‖
        ≤ K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α))) := by
  intro w hw
  rw [mem_reProdIm] at hw
  obtain ⟨hx, hy⟩ := hw
  have hxR : w.re ∈ Ioo A B := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hhc : h ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 hch, hh⟩
  have htop : ‖G (w.re + h * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (h - c')) :=
    norm_upper_le' hG hgc hA hB hc' hh hα0 hK hx₀ hG0 hb w.re hx h ⟨hch, le_rfl⟩
  have hKt : 0 ≤ K * (h ^ (1 - α) / (1 - α)) :=
    mul_nonneg hK (div_nonneg (Real.rpow_nonneg hhc.1.le _) (by linarith))
  split_ifs with hpos
  · have hv := norm_vert_le hxR hpos hy.2.le hh hα hK hb
    calc ‖G w‖ = ‖G (w.re + w.im * I)‖ := by rw [re_add_im]
      _ = ‖G (w.re + h * I) - I * ∫ t in w.im..h, g (w.re + t * I)‖ := by
          rw [C4a3.vertical_ftc hG hgc hxR ⟨hpos, hy.2.trans hh⟩ hhc]
      _ ≤ ‖G (w.re + h * I)‖ + ‖∫ t in w.im..h, g (w.re + t * I)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_I, one_mul]
      _ ≤ K * c' ^ (-α) * ((B' - A') + (h - c')) + K * (h ^ (1 - α) / (1 - α)) :=
          add_le_add htop hv
      _ = K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α)))
            - K * (h ^ (1 - α) / (1 - α)) := by ring
      _ ≤ K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α))) :=
          sub_le_self _ hKt
  · have hs := B3bplus.norm_slice_integral_le hxR ⟨hhc.1.le, le_rfl⟩ hhc hα hb
    calc ‖G (w.re + h * I) - I * ∫ t in (0:ℝ)..h, g (w.re + t * I)‖
        ≤ ‖G (w.re + h * I)‖ + ‖∫ t in (0:ℝ)..h, g (w.re + t * I)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_I, one_mul]
      _ ≤ K * c' ^ (-α) * ((B' - A') + (h - c')) + K * (h ^ (1 - α) / (1 - α)) :=
          add_le_add htop hs
      _ = K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α)))
            - K * (h ^ (1 - α) / (1 - α)) := by ring
      _ ≤ K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α))) :=
          sub_le_self _ hKt

/-- **Edge bound for the explicit iterated primitive, linear in `K a`.** Hypotheses of part 5, plus
`0 ≤ α₀ - N`, a closed sub-interval `[A', B'] ⊂ (A N, B N)` containing `x₀`, and `c' ≤ h < c N`. The
geometric factor multiplying `K a` does not depend on `a` or `f`. -/
theorem iterPrim_edge_bound {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' : ℝ} {f : X → ℂ → ℂ}
    {K : X → ℝ} (a : X)
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1) (hK : 0 ≤ K a)
    (hf : DifferentiableOn ℂ (f a) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f a w‖ ≤ K a * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N) :
    ∀ w ∈ Icc A' B' ×ℂ Ico 0 h,
      ‖(if 0 < w.im then C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a w
        else C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a (w.re + h * I)
          - I * ∫ t in (0:ℝ)..h, C4a.iterPrim f ((x₀ : ℂ) + c' * I) N a (w.re + t * I))‖
        ≤ K a * (∏ j ∈ Finset.range N, C4a3.gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
          * (c' ^ (-(α₀ - (N : ℝ))) * ((B' - A') + (h - c'))
            + 2 * (h ^ (1 - (α₀ - (N : ℝ))) / (1 - (α₀ - (N : ℝ))))) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hsub : Ioo (A N) (B N) ×ℂ Ioo 0 (c N) ⊆ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨(hAm (Nat.zero_le N)).trans_lt hw.1.1, hw.1.2.trans_le (hBm (Nat.zero_le N))⟩,
      ⟨hw.2.1, hw.2.2.trans_le (hcm (Nat.zero_le N))⟩⟩
  have hP : 0 ≤ ∏ j ∈ Finset.range N, C4a3.gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j) :=
    Finset.prod_nonneg fun j hj => C4a3.gam2_nonneg
      ((hx₀ (j + 1)).1.le.trans (hx₀ (j + 1)).2.le) hc'0 (hc' (j + 1)).le
      (hα j (Finset.mem_range.1 hj))
  have hD := C4a4.iterPrim_hasDerivAt_open hf hz0 N
  exact edge_bound (A := A N) (B := B N) (c := c N)
    (fun w hw => hD.2 w (hsub hw)) ((hD.1.mono hsub).continuousOn) hA' hB' ⟨hc'0, hc' N⟩ hch hh
    hαN0 hαN (mul_nonneg hK hP) hx₀' (C4a4.iterPrim_base_eq_zero f _ N a)
    (fun w hw => C4a4.iterPrim_bound a hA hB hc hc'0 hc' hx₀ hα hK hf hb N le_rfl w hw)

end C4a6
end C4a6part


/-! # C4b: integration by parts and the edge limit under a parameter integral (camp 3, pure Mathlib)

Two glue steps for the two-variable boundary-value uniqueness argument. A family `G p k` of iterated
primitives depends on a parameter `p` in a measure space. (1) At a fixed height `y`, repeated integration
by parts against a smooth compactly supported real test function holds after integrating against any
weight `ψ p` in the parameter. (2) If each `F p` is continuous up to the real edge on a closed rectangle and
is bounded there by `M p` with `‖ψ‖ · M` integrable, the weighted parameter integral of the line integrals
`∫ F p (x + iy) χ(x) dx` tends, as `y → 0+`, to the same expression at the edge (dominated convergence).

The file first repeats, unchanged, the one-variable integration-by-parts and edge-limit pieces of B4. -/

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

section PartC4b
open Complex Set MeasureTheory Filter Topology
open scoped ContDiff

namespace C4b

/-- **Parametric integration by parts at a fixed height.** Weighted by any `ψ` on the parameter space,
`∫ ψ p ∫ G p 0 (x+iy) φ(x) dx dμ = (-1)^m ∫ ψ p ∫ G p m (x+iy) φ^(m)(x) dx dμ`. -/
theorem param_ibp {X : Type*} [MeasurableSpace X] (μ : Measure X) {a b y : ℝ} (hab : a ≤ b)
    {G : X → ℕ → ℂ → ℂ} {φ : ℝ → ℝ}
    (hG : ∀ p k, ∀ x ∈ uIcc a b, HasDerivAt (G p (k + 1)) (G p k (x + y * I)) (x + y * I))
    (hc0 : ∀ p, ContinuousOn (fun x : ℝ => G p 0 (x + y * I)) (uIcc a b))
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (ψ : X → ℂ) (m : ℕ) :
    ∫ p, ψ p * (∫ x : ℝ, G p 0 (x + y * I) * (φ x : ℂ)) ∂μ =
      (-1) ^ m * ∫ p, ψ p * (∫ x : ℝ, G p m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ)) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [B4.ibp_line hab (hG p) (hc0 p) hφ hsupp m]
  ring

lemma mem_rect_line {a b c x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc 0 c) :
    (x : ℂ) + y * I ∈ Icc a b ×ℂ Icc 0 c := by
  rw [mem_reProdIm]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  exact ⟨hx, hy⟩

/-- **Edge limit under a parameter integral (dominated convergence).** -/
theorem tendsto_param_line_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {F : X → ℂ → ℂ}
    (hF : ∀ p, ContinuousOn (F p) (Icc a b ×ℂ Icc 0 c)) {χ : ℝ → ℂ} (hχ : Continuous χ)
    {Cχ : ℝ} (hCχ : ∀ x, ‖χ x‖ ≤ Cχ) {M : X → ℝ}
    (hM : ∀ p, ∀ w ∈ Icc a b ×ℂ Icc 0 c, ‖F p w‖ ≤ M p) {ψ : X → ℂ}
    (hint : Integrable (fun p => ‖ψ p‖ * M p) μ)
    (hmeas : ∀ y ∈ Ioo 0 c,
      AEStronglyMeasurable (fun p => ψ p * ∫ x in a..b, F p (x + y * I) * χ x) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x in a..b, F p (x + y * I) * χ x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, ψ p * (∫ x in a..b, F p (x + (0:ℝ) * I) * χ x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖ψ p‖ * M p * (Cχ * |b - a|)) ?_ ?_ (hint.mul_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT hc] with y hy
    exact hmeas y hy
  · filter_upwards [Ioo_mem_nhdsGT hc] with y hy
    refine Eventually.of_forall fun p => ?_
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← mul_assoc]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have hw := mem_rect_line (c := c) ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2.le⟩
    have h1 := hM p _ hw
    rw [norm_mul]
    exact mul_le_mul h1 (hCχ x) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact Eventually.of_forall fun p =>
      (B4.tendsto_line_integral hab hc (hF p) hχ).const_mul (ψ p)

/-- **IBP followed by the edge limit, under a parameter integral.** If `G p (k+1)` is a primitive of
`G p k` on every line of height `y ∈ (0, c)`, and `E p` is a function that is continuous up to the edge and agrees with
`G p m` above it (e.g. the edge extension of the iterated primitive), then the weighted pairings of `G p 0`
with `φ` converge, as `y → 0+`, to `(-1)^m` times the weighted pairing of the edge values of `E p` with `φ^(m)`. -/
theorem tendsto_param_ibp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {G : X → ℕ → ℂ → ℂ} {E : X → ℂ → ℂ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (m : ℕ)
    (hG : ∀ y ∈ Ioo 0 c, ∀ p k, ∀ x ∈ uIcc a b,
      HasDerivAt (G p (k + 1)) (G p k (x + y * I)) (x + y * I))
    (hc0 : ∀ y ∈ Ioo 0 c, ∀ p, ContinuousOn (fun x : ℝ => G p 0 (x + y * I)) (uIcc a b))
    (hE : ∀ p, ∀ y ∈ Ioo 0 c, ∀ x : ℝ, E p (x + y * I) = G p m (x + y * I))
    (hF : ∀ p, ContinuousOn (E p) (Icc a b ×ℂ Icc 0 c))
    {Cχ : ℝ} (hCχ : ∀ x, ‖((iteratedDeriv m φ x : ℝ) : ℂ)‖ ≤ Cχ) {M : X → ℝ}
    (hM : ∀ p, ∀ w ∈ Icc a b ×ℂ Icc 0 c, ‖E p w‖ ≤ M p) {ψ : X → ℂ}
    (hint : Integrable (fun p => ‖ψ p‖ * M p) μ)
    (hmeas : ∀ y ∈ Ioo 0 c, AEStronglyMeasurable
      (fun p => ψ p * ∫ x in a..b, E p (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ)) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x : ℝ, G p 0 (x + y * I) * (φ x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ m * ∫ p, ψ p *
        (∫ x in a..b, E p (x + (0:ℝ) * I) * ((iteratedDeriv m φ x : ℝ) : ℂ)) ∂μ)) := by
  have hχ : Continuous (fun x => ((iteratedDeriv m φ x : ℝ) : ℂ)) :=
    continuous_ofReal.comp (B4.contDiff_iteratedDeriv hφ m).continuous
  have hlim := (tendsto_param_line_integral hab hc hF hχ hCχ hM hint hmeas).const_mul ((-1) ^ m)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hc] with y hy
  rw [param_ibp μ hab (hG y hy) (hc0 y hy) hφ hsupp ψ m]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  have e1 : ∫ x : ℝ, G p m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) =
      ∫ x in a..b, G p m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [B4.iteratedDeriv_eq_zero_of_notMem (fun h => hx (Ioo_subset_Ioc_self (hsupp h))) m,
      ofReal_zero, mul_zero]
  have e2 : ∫ x in a..b, E p (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) =
      ∫ x in a..b, G p m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [hE p y hy x]
  rw [e2, e1]

end C4b
end PartC4b

section C4adpart
open Complex Set MeasureTheory Filter Topology
open scoped ContDiff

namespace C4ad

variable {X : Type*}

/-- The edge extension of the `(N+1)`-st explicit iterated primitive with cut height `h`. -/
noncomputable def edgeExt (f : X → ℂ → ℂ) (z : ℂ) (N : ℕ) (h : ℝ) (p : X) (w : ℂ) : ℂ :=
  if 0 < w.im then C4a.iterPrim f z (N + 1) p w
  else C4a.iterPrim f z (N + 1) p (w.re + h * I)
    - I * ∫ t in (0:ℝ)..h, C4a.iterPrim f z N p (w.re + t * I)

/-- **Adapter C4a → C4b.** Under the per-parameter hypotheses of parts 4-6 (uniform geometry), a smooth
test function supported in `(A', B')`, integrability of `‖ψ‖ · K`, and measurability in `p` of the
weighted line integrals, the weighted pairings converge to the weighted edge pairing. -/
theorem tendsto_iterPrim_ibp [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo A' B')
    {Cχ : ℝ} (hCχ : ∀ x, ‖((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)‖ ≤ Cχ)
    {ψ : X → ℂ} (hint : Integrable (fun p => ‖ψ p‖ * K p) μ)
    (hmeas : ∀ y ∈ Ioo 0 c'', AEStronglyMeasurable (fun p => ψ p *
      ∫ x in A'..B', edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
        * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x : ℝ, f p (x + y * I) * (φ x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p, ψ p *
        (∫ x in A'..B', edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ)) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hxR : ∀ x ∈ uIcc A' B', x ∈ Ioo (A 0) (B 0) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ⟨(hAm (Nat.zero_le N)).trans_lt (hA'.trans_le hx.1),
      (hx.2.trans_lt hB').trans_le (hBm (Nat.zero_le N))⟩
  have hyc : ∀ y ∈ Ioo 0 c'', y < c 0 := fun y hy =>
    ((hy.2.trans hc'').trans hh).trans_le (hcm (Nat.zero_le N))
  have hsubR : Icc A' B' ×ℂ Icc 0 c'' ⊆ Ioo (A N) (B N) ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hsubR' : Icc A' B' ×ℂ Icc 0 c'' ⊆ Icc A' B' ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨hw.1, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hG : ∀ y ∈ Ioo 0 c'', ∀ (p : X) (k : ℕ), ∀ x ∈ uIcc A' B',
      HasDerivAt (C4a.iterPrim f ((x₀ : ℂ) + c' * I) (k + 1) p)
        (C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I)) (x + y * I) :=
    fun y hy p k x hx => (C4a4.iterPrim_hasDerivAt_open (hf p) hz0 k).2 _
      (C4a3.mem_rect (hxR x hx) ⟨hy.1, hyc y hy⟩)
  have hc0 : ∀ y ∈ Ioo 0 c'', ∀ p, ContinuousOn
      (fun x : ℝ => C4a.iterPrim f ((x₀ : ℂ) + c' * I) 0 p (x + y * I)) (uIcc A' B') :=
    fun y hy p => (hf p).continuousOn.comp (by fun_prop)
      (fun x hx => C4a3.mem_rect (hxR x hx) ⟨hy.1, hyc y hy⟩)
  have hE : ∀ p, ∀ y ∈ Ioo 0 c'', ∀ x : ℝ, edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
      = C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) p (x + y * I) := by
    intro p y hy x
    have hpos : 0 < ((x : ℂ) + y * I).im := by simpa using hy.1
    unfold edgeExt
    rw [if_pos hpos]
  have hF : ∀ p, ContinuousOn (edgeExt f ((x₀ : ℂ) + c' * I) N h p) (Icc A' B' ×ℂ Icc 0 c'') :=
    fun p => (C4a5.iterPrim_edge_continuousOn p hA hB hc hc'0 hc' hx₀ hα hαN (hK p) (hf p) (hb p)
      ⟨hc''0.trans hc'', hh⟩).mono hsubR
  obtain ⟨Γ, hM⟩ : ∃ Γ : ℝ, ∀ p, ∀ w ∈ Icc A' B' ×ℂ Icc 0 c'',
      ‖edgeExt f ((x₀ : ℂ) + c' * I) N h p w‖ ≤ K p * Γ :=
    ⟨_, fun p w hw => (C4a6.iterPrim_edge_bound p hA hB hc hc'0 hc' hx₀ hα hαN0 hαN (hK p) (hf p)
      (hb p) hA' hB' hx₀' hch hh w (hsubR' hw)).trans_eq (mul_assoc _ _ _)⟩
  have hint' : Integrable (fun p => ‖ψ p‖ * (K p * Γ)) μ :=
    (hint.mul_const Γ).congr (Filter.Eventually.of_forall fun p => mul_assoc _ _ _)
  exact C4b.tendsto_param_ibp (G := fun p k => C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p)
    (E := edgeExt f ((x₀ : ℂ) + c' * I) N h) (M := fun p => K p * Γ)
    hab hc''0 hφ hsupp (N + 1) hG hc0 hE hF hCχ hM hint' hmeas

end C4ad
end C4adpart






section C4mpart
open Complex Set MeasureTheory Filter Topology Function

namespace C4m

variable {X : Type*} [MeasurableSpace X]

lemma mem_line {s t : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ t) :
    (x : ℂ) + y * I ∈ s ×ℂ t := by
  rw [mem_reProdIm]
  simpa using And.intro hx hy

/-- **Line integrals of a jointly measurable integrand are measurable in the parameter.** -/
theorem stronglyMeasurable_line_integral {F : X × ℂ → ℂ} (hF : StronglyMeasurable F)
    {χ : ℝ → ℂ} (hχ : Measurable χ) (a b y : ℝ) :
    StronglyMeasurable (fun p => ∫ x in a..b, F (p, x + y * I) * χ x) := by
  have hm : Measurable fun q : X × ℝ => (q.1, (q.2 : ℂ) + y * I) :=
    measurable_fst.prodMk ((Complex.measurable_ofReal.comp measurable_snd).add_const _)
  have hG : StronglyMeasurable (fun q : X × ℝ => F (q.1, (q.2 : ℂ) + y * I) * χ q.2) :=
    (hF.comp_measurable hm).mul (hχ.comp measurable_snd).stronglyMeasurable
  have h1 := hG.integral_prod_right' (ν := volume.restrict (Ioc a b))
  have h2 := hG.integral_prod_right' (ν := volume.restrict (Ioc b a))
  exact h1.sub h2

/-- **Measurability of the line integrals of the explicit iterated primitive.** If `f` is jointly
strongly measurable and every `f p` is holomorphic on the open rectangle `(A0, B0) ×ℂ (0, c0)`, then for
every height `y ∈ (0, c0)`, every closed segment `[A', B'] ⊂ (A0, B0)` containing `Re z` with `z = x₀ + i c'`,
`0 < c' < c0`, and every step `k`, the line integral against a measurable `χ` is strongly measurable in `p`. -/
theorem stronglyMeasurable_iterPrim_line {A0 B0 c0 c' x₀ A' B' y : ℝ} {f : X → ℂ → ℂ}
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo A0 B0 ×ℂ Ioo 0 c0))
    (hc'0 : 0 < c') (hc'c : c' < c0) (hA' : A0 < A') (hB' : B' < B0) (hx₀' : x₀ ∈ Icc A' B')
    (hy : 0 < y) (hyc : y < c0) {χ : ℝ → ℂ} (hχ : Measurable χ) (k : ℕ) :
    StronglyMeasurable (fun p =>
      ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ x) := by
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hlohi : min y c' ≤ max y c' := min_le_max
  have hsub : Icc A' B' ×ℂ Icc (min y c') (max y c') ⊆ Ioo A0 B0 ×ℂ Ioo 0 c0 := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩,
      ⟨(lt_min hy hc'0).trans_le hw.2.1, hw.2.2.trans_lt (max_lt hyc hc'c)⟩⟩
  have hz : (x₀ : ℂ) + c' * I ∈ Icc A' B' ×ℂ Icc (min y c') (max y c') :=
    mem_line hx₀' ⟨min_le_right _ _, le_max_right _ _⟩
  have hcont : ∀ p, ContinuousOn (f p) (Icc A' B' ×ℂ Icc (min y c') (max y c')) :=
    fun p => (hf p).continuousOn.mono hsub
  obtain ⟨F, hF, hFeq⟩ := C4a4.iterPrim_measurable_on_rect hab hlohi hfm hcont hz k
  have e : (fun p => ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ x) =
      fun p => ∫ x in A'..B', F (p, x + y * I) * χ x := by
    funext p
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hFeq p _ (mem_line hx ⟨min_le_left _ _, le_max_left _ _⟩)]
  rw [e]
  exact stronglyMeasurable_line_integral hF hχ A' B' y

/-- **The measurability hypothesis of the parametric DCT step**, for every height in `(0, c'')`
with `c'' ≤ c0`, given an a.e.-strongly measurable weight `ψ`. -/
theorem aestronglyMeasurable_weighted {μ : Measure X} {A0 B0 c0 c' c'' x₀ A' B' : ℝ}
    {f : X → ℂ → ℂ} (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo A0 B0 ×ℂ Ioo 0 c0))
    (hc'0 : 0 < c') (hc'c : c' < c0) (hA' : A0 < A') (hB' : B' < B0) (hx₀' : x₀ ∈ Icc A' B')
    (hc'' : c'' ≤ c0) {χ : ℝ → ℂ} (hχ : Measurable χ) {ψ : X → ℂ}
    (hψ : AEStronglyMeasurable ψ μ) (k : ℕ) :
    ∀ y ∈ Ioo 0 c'', AEStronglyMeasurable (fun p => ψ p *
      ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ x) μ :=
  fun y hy => hψ.mul (stronglyMeasurable_iterPrim_line hfm hf hc'0 hc'c hA' hB' hx₀' hy.1
    (hy.2.trans_le hc'') hχ k).aestronglyMeasurable

end C4m
end C4mpart


section C4admpart
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4adm

variable {X : Type*}

/-- **Adapter without the measurability hypothesis.** -/
theorem tendsto_iterPrim_ibp [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo A' B')
    {Cχ : ℝ} (hCχ : ∀ x, ‖((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)‖ ≤ Cχ)
    {ψ : X → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hint : Integrable (fun p => ‖ψ p‖ * K p) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x : ℝ, f p (x + y * I) * (φ x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p, ψ p *
        (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ)) := by
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hA0 : A 0 < A' := (hAm (Nat.zero_le N)).trans_lt hA'
  have hB0 : B' < B 0 := hB'.trans_le (hBm (Nat.zero_le N))
  have hc0 : c'' ≤ c 0 := ((hc''.trans hh).trans_le (hcm (Nat.zero_le N))).le
  have hχ : Measurable (fun x => ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) :=
    (continuous_ofReal.comp (B4.contDiff_iteratedDeriv hφ (N + 1)).continuous).measurable
  have hmeas0 := C4m.aestronglyMeasurable_weighted (μ := μ) hfm hf hc'0 (hc' 0) hA0 hB0 hx₀' hc0
    hχ hψ (N + 1)
  refine C4ad.tendsto_iterPrim_ibp hA hB hc hc'0 hc' hx₀ hα hαN0 hαN hK hf hb hA' hB' hx₀' hch hh
    hc''0 hc'' hφ hsupp hCχ hint ?_
  intro y hy
  have e : (fun p => ψ p * ∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
        * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) =
      fun p => ψ p * ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) p (x + y * I)
        * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ) := by
    funext p
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos : 0 < ((x : ℂ) + y * I).im := by simpa using hy.1
    beta_reduce
    unfold C4ad.edgeExt
    rw [if_pos hpos]
  rw [e]
  exact hmeas0 y hy

end C4adm
end C4admpart


section C4ampart
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4am

variable {X : Type*}

/-- Every derivative of a smooth function supported in `(a, b)` is bounded (copied unchanged from C4ad2). -/
theorem exists_bound_iteratedDeriv {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Ioo a b) (m : ℕ) :
    ∃ C : ℝ, ∀ x, ‖((iteratedDeriv m φ x : ℝ) : ℂ)‖ ≤ C := by
  have hcs : HasCompactSupport (iteratedDeriv m φ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      ((B4.tsupport_iteratedDeriv_subset m).trans (hsupp.trans Ioo_subset_Icc_self))
  obtain ⟨C, hC⟩ := (B4.contDiff_iteratedDeriv hφ m).continuous.bounded_above_of_compact_support hcs
  exact ⟨C, fun x => by simpa [Complex.norm_real] using hC x⟩

/-- **Merged adapter**: `C4adm.tendsto_iterPrim_ibp` with neither the sup bound `hCχ` nor a measurability
hypothesis in `p`. -/
theorem tendsto_iterPrim_ibp [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo A' B')
    {ψ : X → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hint : Integrable (fun p => ‖ψ p‖ * K p) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x : ℝ, f p (x + y * I) * (φ x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p, ψ p *
        (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ)) := by
  obtain ⟨Cχ, hCχ⟩ := exists_bound_iteratedDeriv hφ hsupp (N + 1)
  exact C4adm.tendsto_iterPrim_ibp hA hB hc hc'0 hc' hx₀ hα hαN0 hαN hK hfm hf hb hA' hB' hx₀' hch hh
    hc''0 hc'' hφ hsupp hCχ hψ hint

end C4am
end C4ampart

section PartC4e3
open Complex Set MeasureTheory Filter Topology
open scoped ContDiff

namespace C4e3

/-- **IBP under a parameter integral, test depending on the parameter.** Same as `C4b.param_ibp`, but the
smooth compactly supported test `Φ p` may change with `p` (needed for tests that are not products in the
parameter and the line variable). -/
theorem param_ibp_dep {X : Type*} [MeasurableSpace X] (μ : Measure X) {a b y : ℝ} (hab : a ≤ b)
    {G : X → ℕ → ℂ → ℂ} {Φ : X → ℝ → ℝ}
    (hG : ∀ p k, ∀ x ∈ uIcc a b, HasDerivAt (G p (k + 1)) (G p k (x + y * I)) (x + y * I))
    (hc0 : ∀ p, ContinuousOn (fun x : ℝ => G p 0 (x + y * I)) (uIcc a b))
    (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p, tsupport (Φ p) ⊆ Ioo a b) (m : ℕ) :
    ∫ p, (∫ x : ℝ, G p 0 (x + y * I) * (Φ p x : ℂ)) ∂μ =
      (-1) ^ m * ∫ p, (∫ x : ℝ, G p m (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  exact B4.ibp_line hab (hG p) (hc0 p) (hΦ p) (hsupp p) m

/-- **Edge limit under a parameter integral, weight depending on the parameter.** `χ p` continuous with a
bound `Cχ` uniform in `p`, `F p` continuous up to the edge on a closed rectangle with bound `M p`, `M`
integrable: the parameter integral of `∫_a^b F p (x + iy) χ p x dx` tends to the edge value as `y → 0+`. -/
theorem tendsto_param_line_integral_dep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {F : X → ℂ → ℂ}
    (hF : ∀ p, ContinuousOn (F p) (Icc a b ×ℂ Icc 0 c)) {χ : X → ℝ → ℂ} (hχ : ∀ p, Continuous (χ p))
    {Cχ : ℝ} (hCχ : ∀ p x, ‖χ p x‖ ≤ Cχ) {M : X → ℝ}
    (hM : ∀ p, ∀ w ∈ Icc a b ×ℂ Icc 0 c, ‖F p w‖ ≤ M p)
    (hint : Integrable M μ)
    (hmeas : ∀ y ∈ Ioo 0 c,
      AEStronglyMeasurable (fun p => ∫ x in a..b, F p (x + y * I) * χ p x) μ) :
    Tendsto (fun y : ℝ => ∫ p, (∫ x in a..b, F p (x + y * I) * χ p x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, (∫ x in a..b, F p (x + (0:ℝ) * I) * χ p x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => M p * (Cχ * |b - a|)) ?_ ?_ (hint.mul_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT hc] with y hy
    exact hmeas y hy
  · filter_upwards [Ioo_mem_nhdsGT hc] with y hy
    refine Eventually.of_forall fun p => ?_
    rw [← mul_assoc]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have hw := C4b.mem_rect_line (c := c) ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2.le⟩
    have h1 := hM p _ hw
    rw [norm_mul]
    exact mul_le_mul h1 (hCχ p x) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact Eventually.of_forall fun p => B4.tendsto_line_integral hab hc (hF p) (hχ p)

/-- **IBP followed by the edge limit, parameter-dependent test.** As `C4b.tendsto_param_ibp`, with the
test `Φ p` depending on `p` and a bound `Cχ` on all `(Φ p)^(m)` uniform in `p`. -/
theorem tendsto_param_ibp_dep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {G : X → ℕ → ℂ → ℂ} {E : X → ℂ → ℂ}
    {Φ : X → ℝ → ℝ} (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p, tsupport (Φ p) ⊆ Ioo a b) (m : ℕ)
    (hG : ∀ y ∈ Ioo 0 c, ∀ p k, ∀ x ∈ uIcc a b,
      HasDerivAt (G p (k + 1)) (G p k (x + y * I)) (x + y * I))
    (hc0 : ∀ y ∈ Ioo 0 c, ∀ p, ContinuousOn (fun x : ℝ => G p 0 (x + y * I)) (uIcc a b))
    (hE : ∀ p, ∀ y ∈ Ioo 0 c, ∀ x : ℝ, E p (x + y * I) = G p m (x + y * I))
    (hF : ∀ p, ContinuousOn (E p) (Icc a b ×ℂ Icc 0 c))
    {Cχ : ℝ} (hCχ : ∀ p x, ‖((iteratedDeriv m (Φ p) x : ℝ) : ℂ)‖ ≤ Cχ) {M : X → ℝ}
    (hM : ∀ p, ∀ w ∈ Icc a b ×ℂ Icc 0 c, ‖E p w‖ ≤ M p)
    (hint : Integrable M μ)
    (hmeas : ∀ y ∈ Ioo 0 c, AEStronglyMeasurable
      (fun p => ∫ x in a..b, E p (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)) μ) :
    Tendsto (fun y : ℝ => ∫ p, (∫ x : ℝ, G p 0 (x + y * I) * (Φ p x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ m * ∫ p,
        (∫ x in a..b, E p (x + (0:ℝ) * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)) ∂μ)) := by
  have hχ : ∀ p, Continuous (fun x => ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)) := fun p =>
    continuous_ofReal.comp (B4.contDiff_iteratedDeriv (hΦ p) m).continuous
  have hlim := (tendsto_param_line_integral_dep (χ := fun p x => ((iteratedDeriv m (Φ p) x : ℝ) : ℂ))
    hab hc hF hχ hCχ hM hint hmeas).const_mul ((-1) ^ m)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hc] with y hy
  rw [param_ibp_dep μ hab (hG y hy) (hc0 y hy) hΦ hsupp m]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  have e1 : ∫ x : ℝ, G p m (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) =
      ∫ x in a..b, G p m (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [B4.iteratedDeriv_eq_zero_of_notMem (fun h => hx (Ioo_subset_Ioc_self (hsupp p h))) m,
      ofReal_zero, mul_zero]
  have e2 : ∫ x in a..b, E p (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) =
      ∫ x in a..b, G p m (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [hE p y hy x]
  rw [e2, e1]

end C4e3
end PartC4e3

section C4e5part
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4e5

variable {X : Type*}

/-- **Adapter C4a → C4e3 (parameter-dependent test).** As `C4ad.tendsto_iterPrim_ibp`, but the smooth test
`Φ p`, supported in `(A', B')` for every `p`, may depend on the parameter; `K` integrable, a bound on
`(Φ p)^(N+1)` uniform in `p`, and measurability in `p` of the edge line integrals. -/
theorem tendsto_iterPrim_ibp_dep [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {Φ : X → ℝ → ℝ} (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p, tsupport (Φ p) ⊆ Ioo A' B')
    {Cχ : ℝ} (hCχ : ∀ p x, ‖((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)‖ ≤ Cχ)
    (hint : Integrable K μ)
    (hmeas : ∀ y ∈ Ioo 0 c'', AEStronglyMeasurable (fun p =>
      ∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
        * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)) μ) :
    Tendsto (fun y : ℝ => ∫ p, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p,
        (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)) ∂μ)) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hxR : ∀ x ∈ uIcc A' B', x ∈ Ioo (A 0) (B 0) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ⟨(hAm (Nat.zero_le N)).trans_lt (hA'.trans_le hx.1),
      (hx.2.trans_lt hB').trans_le (hBm (Nat.zero_le N))⟩
  have hyc : ∀ y ∈ Ioo 0 c'', y < c 0 := fun y hy =>
    ((hy.2.trans hc'').trans hh).trans_le (hcm (Nat.zero_le N))
  have hsubR : Icc A' B' ×ℂ Icc 0 c'' ⊆ Ioo (A N) (B N) ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hsubR' : Icc A' B' ×ℂ Icc 0 c'' ⊆ Icc A' B' ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨hw.1, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hG : ∀ y ∈ Ioo 0 c'', ∀ (p : X) (k : ℕ), ∀ x ∈ uIcc A' B',
      HasDerivAt (C4a.iterPrim f ((x₀ : ℂ) + c' * I) (k + 1) p)
        (C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I)) (x + y * I) :=
    fun y hy p k x hx => (C4a4.iterPrim_hasDerivAt_open (hf p) hz0 k).2 _
      (C4a3.mem_rect (hxR x hx) ⟨hy.1, hyc y hy⟩)
  have hc0 : ∀ y ∈ Ioo 0 c'', ∀ p, ContinuousOn
      (fun x : ℝ => C4a.iterPrim f ((x₀ : ℂ) + c' * I) 0 p (x + y * I)) (uIcc A' B') :=
    fun y hy p => (hf p).continuousOn.comp (by fun_prop)
      (fun x hx => C4a3.mem_rect (hxR x hx) ⟨hy.1, hyc y hy⟩)
  have hE : ∀ p, ∀ y ∈ Ioo 0 c'', ∀ x : ℝ, C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
      = C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) p (x + y * I) := by
    intro p y hy x
    have hpos : 0 < ((x : ℂ) + y * I).im := by simpa using hy.1
    unfold C4ad.edgeExt
    rw [if_pos hpos]
  have hF : ∀ p, ContinuousOn (C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p) (Icc A' B' ×ℂ Icc 0 c'') :=
    fun p => (C4a5.iterPrim_edge_continuousOn p hA hB hc hc'0 hc' hx₀ hα hαN (hK p) (hf p) (hb p)
      ⟨hc''0.trans hc'', hh⟩).mono hsubR
  obtain ⟨Γ, hM⟩ : ∃ Γ : ℝ, ∀ p, ∀ w ∈ Icc A' B' ×ℂ Icc 0 c'',
      ‖C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p w‖ ≤ K p * Γ :=
    ⟨_, fun p w hw => (C4a6.iterPrim_edge_bound p hA hB hc hc'0 hc' hx₀ hα hαN0 hαN (hK p) (hf p)
      (hb p) hA' hB' hx₀' hch hh w (hsubR' hw)).trans_eq (mul_assoc _ _ _)⟩
  exact C4e3.tendsto_param_ibp_dep (G := fun p k => C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p)
    (E := C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h) (M := fun p => K p * Γ)
    hab hc''0 hΦ hsupp (N + 1) hG hc0 hE hF hCχ hM (hint.mul_const Γ) hmeas

end C4e5
end C4e5part


section C4e6part
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4e6

variable {X : Type*} [MeasurableSpace X]

/-- **Line integrals with a parameter-dependent weight are measurable in the parameter.** -/
theorem stronglyMeasurable_line_integral_dep {F : X × ℂ → ℂ} (hF : StronglyMeasurable F)
    {χ : X × ℝ → ℂ} (hχ : Measurable χ) (a b y : ℝ) :
    StronglyMeasurable (fun p => ∫ x in a..b, F (p, x + y * I) * χ (p, x)) := by
  have hm : Measurable fun q : X × ℝ => (q.1, (q.2 : ℂ) + y * I) :=
    measurable_fst.prodMk ((Complex.measurable_ofReal.comp measurable_snd).add_const _)
  have hG : StronglyMeasurable (fun q : X × ℝ => F (q.1, (q.2 : ℂ) + y * I) * χ q) :=
    (hF.comp_measurable hm).mul hχ.stronglyMeasurable
  have h1 := hG.integral_prod_right' (ν := volume.restrict (Ioc a b))
  have h2 := hG.integral_prod_right' (ν := volume.restrict (Ioc b a))
  exact h1.sub h2

/-- **Measurability of the line integrals of the iterated primitive against a parameter-dependent weight.** -/
theorem stronglyMeasurable_iterPrim_line_dep {A0 B0 c0 c' x₀ A' B' y : ℝ} {f : X → ℂ → ℂ}
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo A0 B0 ×ℂ Ioo 0 c0))
    (hc'0 : 0 < c') (hc'c : c' < c0) (hA' : A0 < A') (hB' : B' < B0) (hx₀' : x₀ ∈ Icc A' B')
    (hy : 0 < y) (hyc : y < c0) {χ : X × ℝ → ℂ} (hχ : Measurable χ) (k : ℕ) :
    StronglyMeasurable (fun p =>
      ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ (p, x)) := by
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hlohi : min y c' ≤ max y c' := min_le_max
  have hsub : Icc A' B' ×ℂ Icc (min y c') (max y c') ⊆ Ioo A0 B0 ×ℂ Ioo 0 c0 := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩,
      ⟨(lt_min hy hc'0).trans_le hw.2.1, hw.2.2.trans_lt (max_lt hyc hc'c)⟩⟩
  have hz : (x₀ : ℂ) + c' * I ∈ Icc A' B' ×ℂ Icc (min y c') (max y c') :=
    C4m.mem_line hx₀' ⟨min_le_right _ _, le_max_right _ _⟩
  have hcont : ∀ p, ContinuousOn (f p) (Icc A' B' ×ℂ Icc (min y c') (max y c')) :=
    fun p => (hf p).continuousOn.mono hsub
  obtain ⟨F, hF, hFeq⟩ := C4a4.iterPrim_measurable_on_rect hab hlohi hfm hcont hz k
  have e : (fun p => ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ (p, x)) =
      fun p => ∫ x in A'..B', F (p, x + y * I) * χ (p, x) := by
    funext p
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hFeq p _ (C4m.mem_line hx ⟨min_le_left _ _, le_max_left _ _⟩)]
  rw [e]
  exact stronglyMeasurable_line_integral_dep hF hχ A' B' y

/-- **Parameter-dependent adapter without the measurability hypothesis.** As
`C4e5.tendsto_iterPrim_ibp_dep`, with `hmeas` replaced by joint strong measurability of `f` and joint
measurability of `(p, x) ↦ (Φ p)^(N+1)(x)`. -/
theorem tendsto_iterPrim_ibp_dep {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {Φ : X → ℝ → ℝ} (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p, tsupport (Φ p) ⊆ Ioo A' B')
    {Cχ : ℝ} (hCχ : ∀ p x, ‖((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)‖ ≤ Cχ)
    (hint : Integrable K μ)
    (hΦm : Measurable (fun q : X × ℝ => iteratedDeriv (N + 1) (Φ q.1) q.2)) :
    Tendsto (fun y : ℝ => ∫ p, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p,
        (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)) ∂μ)) := by
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hA0 : A 0 < A' := (hAm (Nat.zero_le N)).trans_lt hA'
  have hB0 : B' < B 0 := hB'.trans_le (hBm (Nat.zero_le N))
  have hc0 : c'' < c 0 := (hc''.trans hh).trans_le (hcm (Nat.zero_le N))
  have hχ : Measurable (fun q : X × ℝ => ((iteratedDeriv (N + 1) (Φ q.1) q.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp hΦm
  refine C4e5.tendsto_iterPrim_ibp_dep hA hB hc hc'0 hc' hx₀ hα hαN0 hαN hK hf hb hA' hB' hx₀' hch hh
    hc''0 hc'' hΦ hsupp hCχ hint ?_
  intro y hy
  have e : (fun p => ∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
        * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)) =
      fun p => ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) p (x + y * I)
        * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ) := by
    funext p
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos : 0 < ((x : ℂ) + y * I).im := by simpa using hy.1
    beta_reduce
    unfold C4ad.edgeExt
    rw [if_pos hpos]
  rw [e]
  exact (stronglyMeasurable_iterPrim_line_dep (χ := fun q : X × ℝ =>
    ((iteratedDeriv (N + 1) (Φ q.1) q.2 : ℝ) : ℂ)) hfm hf hc'0 (hc' 0) hA0 hB0 hx₀' hy.1
    (hy.2.trans hc0) hχ (N + 1)).aestronglyMeasurable

end C4e6
end C4e6part

#print axioms C4e6.stronglyMeasurable_line_integral_dep
#print axioms C4e6.stronglyMeasurable_iterPrim_line_dep
#print axioms C4e6.tendsto_iterPrim_ibp_dep
