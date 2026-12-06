import Mathlib
/-!
# B3b: primitives on rectangles (camp 3, pure Mathlib)

Holomorphic functions have primitives on rectangles, more generally on open sets of the form `s ×ℂ t` with `s`, `t`
order-connected. Mathlib (`HasPrimitives.lean`) has this only for balls
(`IsConservativeOn.isExactOn_ball`) and for `univ`. Proof: the wedge integral from a fixed base point
is additive inside `s ×ℂ t` and locally equals `const + wedgeIntegral z · f`, whose derivative at `z`
is Mathlib's ball lemma `IsConservativeOn.hasDerivAt_wedgeIntegral`.
-/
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

/-- Iterated primitives (used by the n = 2 boundary-value step): a chain `G 0 = f`, `(G (k+1))' = G k` on `U`. -/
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

#print axioms B3b.hasDerivAt_wedgeIntegral
#print axioms DifferentiableOn.isExactOn_rect
#print axioms B3b.exists_iterated_primitive
