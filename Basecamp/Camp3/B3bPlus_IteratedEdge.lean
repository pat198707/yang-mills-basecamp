import Mathlib
section B3bpart
/-!
# B3b+: iterated primitives with continuous edge values (camp 3, pure Mathlib)

Part 0 repeats B3b (holomorphic functions have primitives on rectangles, more generally on open sets of the form `s ×ℂ t` with `s`, `t`
order-connected. Mathlib (`HasPrimitives.lean`) has this only for balls
(`IsConservativeOn.isExactOn_ball`) and for `univ`. Proof: the wedge integral from a fixed base point
is additive inside `s ×ℂ t` and locally equals `const + wedgeIntegral z · f`, whose derivative at `z`
is Mathlib's ball lemma `IsConservativeOn.hasDerivAt_wedgeIntegral`.)

Main theorem `B3bplus.iterated_edge`: if `f` is holomorphic on `Ioo A B ×ℂ Ioo 0 c` with
`‖f z‖ ≤ K · (Im z)^(-N)`, then it has an `(N+1)`-fold primitive chain whose top member, extended to the
edge `Im z = 0` by its vertical limit, is continuous up to the edge on a smaller rectangle.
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

end B3bpart

/-! B3b+ part 1: step lemma.
Vertical FTC for a primitive on the rectangle `Ioo A B ×ℂ Ioo 0 c`, the `y^(-α)` bound on the vertical
integral, the explicit rpow integral bounds for α > 1 and α < 1, and integrability of the vertical slice
down to `Im = 0` when α < 1 (the source of continuity up to the edge). -/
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

/-! ### Part 3: iteration `N + 1/2 → 1/2` and the main statement. -/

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

#print axioms B3b.exists_iterated_primitive
#print axioms B3bplus.step_bound
#print axioms B3bplus.edge_continuousOn
#print axioms B3bplus.shrink_step
#print axioms B3bplus.iterated_edge
