import Mathlib

/-!
# B4a: du Bois-Reymond lemma, higher order (camp 3, pure Mathlib)

* `B4a.exists_const_of_integral_deriv_mul_eq_zero`: a continuous `u` on `(A, B)` with
  `∫ φ' u = 0` for every smooth `φ` compactly supported in `(A, B)` is constant there.
* `B4a.exists_poly_of_integral_iteratedDeriv_mul_eq_zero`: if `∫ φ^(m) u = 0` for all such `φ`,
  then `u` is a polynomial of degree `< m` on `(A, B)`.

The four root-namespace lemmas at the top (`ContDiff.iteratedDeriv`, `Continuous.ofReal`,
`ContinuousAt.ofReal`, `HasCompactSupport.ofReal`) are small helpers not found under these names
in the pinned Mathlib; they would need renaming before any upstreaming.
-/

open MeasureTheory Set
open scoped ContDiff

/-- Iterated derivatives of a smooth real function are smooth. -/
theorem ContDiff.iteratedDeriv {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m h

/-- Coercion to `ℂ` preserves continuity. -/
theorem Continuous.ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ} (h : Continuous f) :
    Continuous (fun x => (f x : ℂ)) :=
  Complex.continuous_ofReal.comp h

/-- Coercion to `ℂ` preserves continuity at a point. -/
theorem ContinuousAt.ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x : α}
    (h : ContinuousAt f x) : ContinuousAt (fun x => (f x : ℂ)) x :=
  Complex.continuous_ofReal.continuousAt.comp h

/-- Coercion to `ℂ` preserves compact support. -/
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

#print axioms B4a.exists_const_of_integral_deriv_mul_eq_zero
#print axioms B4a.exists_poly_of_integral_iteratedDeriv_mul_eq_zero
