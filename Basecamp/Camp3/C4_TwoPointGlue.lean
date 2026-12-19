import Mathlib
/-! # C4e7: iterated shift averaging of a vanishing derivative pairing (camp 3, pure Mathlib)

If a pairing `Φ ↦ ∫ E(q) · (d/du)^m Φ(q.1)(q.2) dq` on `X × ℝ` vanishes on a class of parameter-dependent smooth
tests that is closed under positive shifts in `u`, then it also vanishes on every `k`-fold shift integral
`I_h^k Φ` of a test in the class (given joint integrability). With `k = m` this gives, via
`C4c2.iteratedDeriv_iterShift`, the vanishing of the pairing of `E` with the `m`-th forward difference of `Φ`.
The C4c part 2 file and the C4e4 file are repeated unchanged below. -/
/-! # C4c part 2: iterated shift integrals turn m-th derivatives into m-th finite differences (camp 3, pure Mathlib)

The C4c part 1 building blocks are copied unchanged below (namespace `C4c1`), followed by section `C4c2`:
* `C4c2.iteratedDeriv_iterShift`: for a smooth `φ`, the m-th derivative of the m-fold shift integral of `φ`
  is the m-th forward difference of `φ` with step `h`.
* `C4c2.contDiff_iterShift`, `C4c2.iterShift_eq_zero_of_notMem`: the m-fold shift integral is smooth and, for
  `0 ≤ h`, vanishes outside `[a - m h, b]` when `φ` vanishes outside `[a, b]`.

Original part 1 header:

Two building blocks for passing from "for every test, for a.e. parameter" to "for a.e. parameter, for every
test in a countable family":
* `C4c1.ae_forall_of_integral_smul_eq_zero`: if each member of a countable family of locally integrable
  functions on a finite-dimensional space integrates to zero against all smooth compactly supported weights,
  then a.e. all members vanish simultaneously.
* `C4c1.hasDerivAt_shiftIntegral`: the shift integral `Φ x = ∫_0^h φ (x + t) dt` of a continuous `φ` has
  derivative `φ (x + h) - φ x`, so a finite difference of a test is the derivative of another test
  (`C4c1.contDiff_shiftIntegral`, `C4c1.shiftIntegral_eq_zero_of_notMem`). -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace C4c1

/-- Countable swap of "for all tests" and "almost everywhere". -/
theorem ae_forall_of_integral_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] {ι : Type*} [Countable ι] {g : ι → E → ℂ}
    (hg : ∀ i, LocallyIntegrable (g i) μ)
    (h : ∀ i, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ p, ψ p • g i p ∂μ = 0) :
    ∀ᵐ p ∂μ, ∀ i, g i p = 0 :=
  ae_all_iff.2 fun i => ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg i) (h i)

/-- The shift integral `∫_0^h φ (x + t) dt`. -/
noncomputable def shiftIntegral (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..h, φ (x + t)

lemma shiftIntegral_eq (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    shiftIntegral h φ x = (∫ u in (0:ℝ)..(x + h), φ u) - ∫ u in (0:ℝ)..x, φ u := by
  unfold shiftIntegral
  rw [intervalIntegral.integral_comp_add_left (fun u => φ u) x, add_zero,
    intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
      (hφ.intervalIntegrable _ _)]

/-- **A finite difference is a derivative.** -/
theorem hasDerivAt_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    HasDerivAt (shiftIntegral h φ) (φ (x + h) - φ x) x := by
  have e : shiftIntegral h φ = fun y => (∫ u in (0:ℝ)..(y + h), φ u) - ∫ u in (0:ℝ)..y, φ u :=
    funext (shiftIntegral_eq h hφ)
  rw [e]
  have h1 : HasDerivAt (fun y => ∫ u in (0:ℝ)..(y + h), φ u) (φ (x + h)) x := by
    have := (hφ.integral_hasStrictDerivAt 0 (x + h)).hasDerivAt
    simpa using this.comp_add_const x h
  exact h1.sub (hφ.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    deriv (shiftIntegral h φ) = fun x => φ (x + h) - φ x :=
  funext fun x => (hasDerivAt_shiftIntegral h hφ x).deriv

/-- The shift integral of a smooth function is smooth. -/
theorem contDiff_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (shiftIntegral h φ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_shiftIntegral h hφ.continuous x).differentiableAt, ?_⟩
  rw [deriv_shiftIntegral h hφ.continuous]
  exact (hφ.comp (contDiff_id.add contDiff_const)).sub hφ

/-- Support of the shift integral: if `φ` vanishes outside `[a, b]` and `0 ≤ h`, the shift integral
vanishes outside `[a - h, b]`. -/
theorem shiftIntegral_eq_zero_of_notMem {h a b : ℝ} (hh : 0 ≤ h) {φ : ℝ → ℝ}
    (hφ : ∀ u, u ∉ Icc a b → φ u = 0) {x : ℝ} (hx : x ∉ Icc (a - h) b) :
    shiftIntegral h φ x = 0 := by
  unfold shiftIntegral
  have hz : ∀ t ∈ uIcc (0:ℝ) h, φ (x + t) = 0 := by
    intro t ht
    rw [uIcc_of_le hh] at ht
    refine hφ _ fun hm => hx ⟨?_, ?_⟩
    · linarith [hm.1, ht.2]
    · linarith [hm.2, ht.1]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) hz]
  simp

end C4c1


namespace C4c2
open C4c1

/-- Forward difference with step `h`: `x ↦ φ (x + h) - φ x`. -/
def fwdDiff (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ (x + h) - φ x

/-- The `m`-fold shift integral. -/
noncomputable def iterShift (h : ℝ) (m : ℕ) (φ : ℝ → ℝ) : ℝ → ℝ := (shiftIntegral h)^[m] φ

lemma iterShift_succ (h : ℝ) (m : ℕ) (φ : ℝ → ℝ) :
    iterShift h (m + 1) φ = shiftIntegral h (iterShift h m φ) := by
  unfold iterShift; rw [Function.iterate_succ_apply']

/-- The `m`-fold shift integral of a smooth function is smooth. -/
theorem contDiff_iterShift (h : ℝ) (m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (iterShift h m φ) := by
  induction m with
  | zero => simpa [iterShift] using hφ
  | succ k ih => rw [iterShift_succ]; exact contDiff_shiftIntegral h ih

/-- Support of the `m`-fold shift integral: inside `[a - m h, b]`. -/
theorem iterShift_eq_zero_of_notMem {h a b : ℝ} (hh : 0 ≤ h) {φ : ℝ → ℝ}
    (hφ : ∀ u, u ∉ Icc a b → φ u = 0) (m : ℕ) {x : ℝ} (hx : x ∉ Icc (a - m * h) b) :
    iterShift h m φ x = 0 := by
  induction m generalizing x with
  | zero => simp only [iterShift, Function.iterate_zero, id]; exact hφ x (by simpa using hx)
  | succ k ih =>
    rw [iterShift_succ]
    refine shiftIntegral_eq_zero_of_notMem hh (a := a - k * h) (b := b) (fun u hu => ih hu) ?_
    intro hm; apply hx; push_cast
    exact ⟨by linarith [hm.1], hm.2⟩

/-- The derivative of a forward difference is the forward difference of the derivative. -/
lemma deriv_fwdDiff {g : ℝ → ℝ} (hg : Differentiable ℝ g) (h : ℝ) :
    deriv (fwdDiff h g) = fwdDiff h (deriv g) := by
  funext x
  have h1 : HasDerivAt (fun y => g (y + h)) (deriv g (x + h)) x :=
    (hg (x + h)).hasDerivAt.comp_add_const x h
  exact (h1.sub (hg x).hasDerivAt).deriv

/-- Iterated derivatives commute with forward differences (smooth case). -/
lemma iteratedDeriv_fwdDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h : ℝ) (k : ℕ) :
    iteratedDeriv k (fwdDiff h ψ) = fwdDiff h (iteratedDeriv k ψ) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_fwdDiff (hψ.differentiable_iteratedDeriv k (by exact_mod_cast ENat.coe_lt_top k)) h

/-- **The m-th derivative of the m-fold shift integral is the m-th forward difference.** For smooth `φ`
and any step `h`, `(d/dx)^m (I_h^m φ) = Δ_h^m φ`. -/
theorem iteratedDeriv_iterShift (h : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    iteratedDeriv m (iterShift h m φ) = (fwdDiff h)^[m] φ := by
  induction m with
  | zero => simp [iterShift]
  | succ k ih =>
    rw [iterShift_succ, iteratedDeriv_succ', deriv_shiftIntegral h (contDiff_iterShift h k hφ).continuous,
      Function.iterate_succ_apply', ← ih]
    exact iteratedDeriv_fwdDiff (contDiff_iterShift h k hφ) h k

end C4c2


/-! # C4e4: averaging a vanishing pairing over shifts (camp 3, pure Mathlib)

Fubini step of the shift trick. A pairing `Ψ ↦ ∫ E · Ψ` on a product space `X × ℝ` vanishes on every shift
`(p, u) ↦ Φ (p, u + t)` of a test `Φ`, for `t` in `(0, h]`. Then it also vanishes on the shift average
`(p, u) ↦ ∫_{(0,h]} Φ (p, u + t) dt`, provided the three-variable integrand is integrable. Iterating gives the
`m`-fold shift integral `I_h^m Φ`, whose `m`-th derivative in `u` is the `m`-th forward difference of `Φ`. -/

open Set MeasureTheory

namespace C4e4

/-- **Shift averaging.** If `∫ E(q) Φ(q.1, q.2 + t) dq = 0` for every `t ∈ (0, h]` and the integrand is
integrable jointly in `(q, t)`, then `∫ E(q) · (∫_{(0,h]} Φ(q.1, q.2 + t) dt) dq = 0`. -/
theorem integral_mul_shiftAvg_eq_zero {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν]
    {E Φ : X × ℝ → ℂ} {h : ℝ}
    (hint : Integrable (fun z : (X × ℝ) × ℝ => E z.1 * Φ (z.1.1, z.1.2 + z.2))
      (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ t ∈ Ioc 0 h, ∫ q, E q * Φ (q.1, q.2 + t) ∂ν = 0) :
    ∫ q, E q * (∫ t in Ioc 0 h, Φ (q.1, q.2 + t)) ∂ν = 0 := by
  have h1 : ∫ q, E q * (∫ t in Ioc 0 h, Φ (q.1, q.2 + t)) ∂ν =
      ∫ q, (∫ t in Ioc 0 h, E q * Φ (q.1, q.2 + t)) ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    exact (integral_const_mul (E q) _).symm
  rw [h1]
  refine (integral_integral_swap (f := fun q t => E q * Φ (q.1, q.2 + t)) hint).trans ?_
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℂ)) (fun t ht => hzero t ht)).trans ?_
  simp

end C4e4


section C4e7part
open Set MeasureTheory Filter
open scoped ContDiff

namespace C4e7
open C4c1 C4c2

/-- Fundamental theorem of calculus for the shift integral. -/
lemma shiftIntegral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h x : ℝ) :
    shiftIntegral h (deriv g) x = g (x + h) - g x := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.1 hg
  unfold shiftIntegral
  rw [intervalIntegral.integral_comp_add_left (deriv g) x, add_zero]
  exact intervalIntegral.integral_deriv_eq_sub (fun y _ => hd y)
    (hd'.continuous.intervalIntegrable _ _)

lemma contDiff_iteratedDeriv' {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k ψ) := by
  rw [iteratedDeriv_eq_iterate]
  exact hψ.iterate_deriv k

/-- **Iterated derivatives commute with the shift integral** (smooth case). -/
theorem iteratedDeriv_shiftIntegral (h : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : ℕ) :
    iteratedDeriv k (shiftIntegral h ψ) = shiftIntegral h (iteratedDeriv k ψ) := by
  cases k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k =>
    rw [iteratedDeriv_succ', deriv_shiftIntegral h hψ.continuous]
    change iteratedDeriv k (C4c2.fwdDiff h ψ) = _
    rw [C4c2.iteratedDeriv_fwdDiff hψ h k]
    funext x
    show iteratedDeriv k ψ (x + h) - iteratedDeriv k ψ x = shiftIntegral h (iteratedDeriv (k + 1) ψ) x
    rw [iteratedDeriv_succ, shiftIntegral_deriv (contDiff_iteratedDeriv' hψ k)]

lemma shiftIntegral_comp_add_const (h s : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    shiftIntegral h (fun u => φ (u + s)) x = shiftIntegral h φ (x + s) := by
  unfold shiftIntegral
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [add_right_comm x t s]

/-- The `k`-fold shift integral commutes with translations. -/
lemma iterShift_comp_add_const (h s : ℝ) (φ : ℝ → ℝ) (k : ℕ) :
    iterShift h k (fun u => φ (u + s)) = fun x => iterShift h k φ (x + s) := by
  induction k with
  | zero => simp [iterShift]
  | succ k ih =>
    rw [iterShift_succ, iterShift_succ, ih]
    funext x
    exact shiftIntegral_comp_add_const h s _ x

variable {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν] {E : X × ℝ → ℂ}

/-- **One averaging step.** A vanishing derivative pairing for all positive shifts of `Ψ` gives a vanishing
pairing for the shift integral of `Ψ`. -/
theorem integral_iteratedDeriv_shiftIntegral_eq_zero {Ψ : X → ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hΨ : ∀ p, ContDiff ℝ ∞ (Ψ p)) (m : ℕ)
    (hint : Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (Ψ z.1.1) (z.1.2 + z.2) : ℝ) : ℂ)) (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ t ∈ Ioc 0 h, ∫ q, E q * ((iteratedDeriv m (Ψ q.1) (q.2 + t) : ℝ) : ℂ) ∂ν = 0) :
    ∫ q, E q * ((iteratedDeriv m (shiftIntegral h (Ψ q.1)) q.2 : ℝ) : ℂ) ∂ν = 0 := by
  have e : ∀ q : X × ℝ, ((iteratedDeriv m (shiftIntegral h (Ψ q.1)) q.2 : ℝ) : ℂ) =
      ∫ t in Ioc 0 h, ((iteratedDeriv m (Ψ q.1) (q.2 + t) : ℝ) : ℂ) := by
    intro q
    rw [iteratedDeriv_shiftIntegral h (hΨ q.1) m]
    unfold shiftIntegral
    rw [intervalIntegral.integral_of_le hh]
    first
      | exact (integral_ofReal (𝕜 := ℂ)).symm
      | exact (integral_complex_ofReal).symm
      | exact integral_ofReal.symm
      | norm_cast
  refine (integral_congr_ae (Eventually.of_forall fun q => ?_)).trans
    (C4e4.integral_mul_shiftAvg_eq_zero (Φ := fun q => ((iteratedDeriv m (Ψ q.1) q.2 : ℝ) : ℂ)) hint hzero)
  show E q * _ = E q * ∫ t in Ioc 0 h, ((iteratedDeriv m (Ψ q.1) (q.2 + t) : ℝ) : ℂ)
  rw [e q]

/-- **Iterated shift averaging.** If the derivative pairing vanishes on a class `S` of parameter-dependent
smooth tests closed under positive `u`-shifts (up to `h`), it vanishes on every `k`-fold shift integral of a
member of `S`, given joint integrability at each stage. -/
theorem integral_iteratedDeriv_iterShift_eq_zero {S : Set (X → ℝ → ℝ)} {h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hS : ∀ Φ ∈ S, ∀ p, ContDiff ℝ ∞ (Φ p))
    (hStr : ∀ Φ ∈ S, ∀ t ∈ Ioc 0 h, (fun p u => Φ p (u + t)) ∈ S)
    (hint : ∀ k, ∀ Φ ∈ S, Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (iterShift h k (Φ z.1.1)) (z.1.2 + z.2) : ℝ) : ℂ))
      (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ Φ ∈ S, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0) :
    ∀ k, ∀ Φ ∈ S, ∫ q, E q * ((iteratedDeriv m (iterShift h k (Φ q.1)) q.2 : ℝ) : ℂ) ∂ν = 0 := by
  intro k
  induction k with
  | zero => intro Φ hΦ; simpa [iterShift] using hzero Φ hΦ
  | succ k ih =>
    intro Φ hΦ
    simp only [iterShift_succ]
    refine integral_iteratedDeriv_shiftIntegral_eq_zero (Ψ := fun p => iterShift h k (Φ p)) hh
      (fun p => contDiff_iterShift h k (hS Φ hΦ p)) m (hint k Φ hΦ) ?_
    intro t ht
    have h1 := ih _ (hStr Φ hΦ t ht)
    simpa only [iterShift_comp_add_const, iteratedDeriv_comp_add_const] using h1

/-- **The forward-difference form.** With `k = m`: the pairing of `E` with the `m`-th forward difference
(step `h`) of every member of `S` vanishes. -/
theorem integral_fwdDiff_eq_zero {S : Set (X → ℝ → ℝ)} {h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hS : ∀ Φ ∈ S, ∀ p, ContDiff ℝ ∞ (Φ p))
    (hStr : ∀ Φ ∈ S, ∀ t ∈ Ioc 0 h, (fun p u => Φ p (u + t)) ∈ S)
    (hint : ∀ k, ∀ Φ ∈ S, Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (iterShift h k (Φ z.1.1)) (z.1.2 + z.2) : ℝ) : ℂ))
      (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ Φ ∈ S, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0)
    {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ S) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0 := by
  have h1 := integral_iteratedDeriv_iterShift_eq_zero hh m hS hStr hint hzero m Φ hΦ
  have e : ∀ p, iteratedDeriv m (iterShift h m (Φ p)) = (C4c2.fwdDiff h)^[m] (Φ p) :=
    fun p => iteratedDeriv_iterShift h (hS Φ hΦ p) m
  simpa only [e] using h1

end C4e7
end C4e7part


section C4e9part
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
end C4e9part

/-! # C4e10: the concrete integrability hint for C4e7 (uniform support + uniform derivative bound).
Joint a.e.-strong measurability of `(q,t) ↦ ∂^m (I_h^k Φ_{q.1}) (q.2 + t)` is still a HYPOTHESIS (`hGm`). -/
section C4e10part
open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e10

lemma abs_shiftIntegral_le {h M : ℝ} (hh : 0 ≤ h) {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ M) (x : ℝ) :
    |C4c1.shiftIntegral h g x| ≤ h * M := by
  unfold C4c1.shiftIntegral
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := M)
    (f := fun t => g (x + t)) (fun t _ => by simpa only [Real.norm_eq_abs] using hg (x + t))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh] at H
  calc _ ≤ M * h := H
    _ = h * M := mul_comm _ _

/-- Uniform bound: `sup |∂^m I_h^k ψ| ≤ h^k · sup |∂^m ψ|`. -/
theorem abs_iteratedDeriv_iterShift_le {h M : ℝ} (hh : 0 ≤ h) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (m : ℕ) (hM : ∀ x, |iteratedDeriv m ψ x| ≤ M) (k : ℕ) (x : ℝ) :
    |iteratedDeriv m (C4c2.iterShift h k ψ) x| ≤ h ^ k * M := by
  induction k generalizing x with
  | zero => simpa [C4c2.iterShift] using hM x
  | succ k ih =>
    rw [C4c2.iterShift_succ, C4e7.iteratedDeriv_shiftIntegral h (C4c2.contDiff_iterShift h k hψ) m]
    calc _ ≤ h * (h ^ k * M) := abs_shiftIntegral_le hh ih x
      _ = h ^ (k + 1) * M := by ring

/-- A function vanishing on an open set has all iterated derivatives vanishing there. -/
theorem iteratedDeriv_eq_zero_of_isOpen {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, f x = 0) : ∀ m : ℕ, ∀ x ∈ U, iteratedDeriv m f x = 0 := by
  intro m
  induction m with
  | zero => intro x hx; simpa using hf x hx
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m f =ᶠ[nhds x] fun _ => (0:ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    rw [hev.deriv_eq]
    simp

/-- Support: `∂^m I_h^k ψ` vanishes off `[a - k h, b]`. -/
theorem iteratedDeriv_iterShift_eq_zero_of_notMem {h a b : ℝ} (hh : 0 ≤ h) {ψ : ℝ → ℝ}
    (hψ : ∀ u, u ∉ Icc a b → ψ u = 0) (k m : ℕ) {x : ℝ} (hx : x ∉ Icc (a - k * h) b) :
    iteratedDeriv m (C4c2.iterShift h k ψ) x = 0 :=
  iteratedDeriv_eq_zero_of_isOpen isClosed_Icc.isOpen_compl
    (fun y hy => C4c2.iterShift_eq_zero_of_notMem hh hψ k hy) m x hx

/-- **The concrete hint for C4e7** (one stage `k`): uniform support `Icc a b`, uniform bound `M` on `∂^m Φ_p`,
`E` integrable on the slab `{q | q.2 ∈ [a - (k+1)h, b]}`, plus joint measurability of the integrand. -/
theorem hint_of_uniform {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν]
    {E : X × ℝ → ℂ} {h a b : ℝ} (hh : 0 ≤ h) (m k : ℕ) {Φ : X → ℝ → ℝ}
    (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p u, u ∉ Icc a b → Φ p u = 0)
    {M : ℝ} (hM : ∀ p x, |iteratedDeriv m (Φ p) x| ≤ M)
    (hE : IntegrableOn E (Prod.snd ⁻¹' Icc (a - (k + 1) * h) b) ν) (hEm : AEStronglyMeasurable E ν)
    (hGm : AEStronglyMeasurable (fun z : (X × ℝ) × ℝ =>
      iteratedDeriv m (C4c2.iterShift h k (Φ z.1.1)) (z.1.2 + z.2)) (ν.prod (volume.restrict (Ioc 0 h)))) :
    Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (C4c2.iterShift h k (Φ z.1.1)) (z.1.2 + z.2) : ℝ) : ℂ))
      (ν.prod (volume.restrict (Ioc 0 h))) := by
  have hfin : volume (Ioc (0:ℝ) h) < ⊤ := by
    first
      | exact measure_Ioc_lt_top
      | simp
  refine C4e9.integrable_mul_of_bound (G := fun z : (X × ℝ) × ℝ =>
      iteratedDeriv m (C4c2.iterShift h k (Φ z.1.1)) (z.1.2 + z.2)) (C := h ^ k * M)
    (measurableSet_Icc.preimage measurable_snd) measurableSet_Ioc hfin hE hEm hGm ?_ ?_
  · intro q t _
    exact abs_iteratedDeriv_iterShift_le hh (hΦ q.1) m (hM q.1) k _
  · intro q t ht hq
    refine iteratedDeriv_iterShift_eq_zero_of_notMem hh (hsupp q.1) k m ?_
    intro hmem
    apply hq
    simp only [mem_preimage, mem_Icc] at hmem ⊢
    obtain ⟨ht1, ht2⟩ := ht
    constructor <;> nlinarith [hmem.1, hmem.2, ht1, ht2]

/-- `hGm` from plain measurability of the uncurried `(p,u) ↦ g p u`. -/
theorem aestronglyMeasurable_shift_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure ((X × ℝ) × ℝ)} {g : X → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    AEStronglyMeasurable (fun z : (X × ℝ) × ℝ => g z.1.1 (z.1.2 + z.2)) μ := by
  have hmap : Measurable (fun z : (X × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)) := by
    first
      | exact measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
      | exact measurable_fst.fst.prod_mk (measurable_fst.snd.add measurable_snd)
  exact (hg.comp hmap).aestronglyMeasurable

end C4e10
end C4e10part


/-! # C4e11: measurability in the parameter (discharges `hGm` of C4e10.hint_of_uniform from measurability of
`(p,u) ↦ ∂^m Φ_p u`). -/
section C4e11part
open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e11

/-- The shift integral preserves joint measurability. -/
theorem measurable_shiftIntegral {X : Type*} [MeasurableSpace X] {g : X → ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun p => C4c1.shiftIntegral h (g p)) := by
  have hF : StronglyMeasurable (fun z : (X × ℝ) × ℝ => g z.1.1 (z.1.2 + z.2)) := by
    have hmap : Measurable (fun z : (X × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)) := by
      first
        | exact measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
        | exact measurable_fst.fst.prod_mk (measurable_fst.snd.add measurable_snd)
    exact (hg.comp hmap).stronglyMeasurable
  have hI : StronglyMeasurable (fun q : X × ℝ =>
      ∫ t, g q.1 (q.2 + t) ∂(volume.restrict (Ioc (0:ℝ) h))) := by
    first
      | exact hF.integral_prod_right'
      | exact StronglyMeasurable.integral_prod_right' (f := fun z : (X × ℝ) × ℝ => g z.1.1 (z.1.2 + z.2)) hF
      | exact hF.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) h))
  have e : (Function.uncurry fun p => C4c1.shiftIntegral h (g p)) =
      fun q : X × ℝ => ∫ t, g q.1 (q.2 + t) ∂(volume.restrict (Ioc (0:ℝ) h)) := by
    funext q
    obtain ⟨p, x⟩ := q
    show C4c1.shiftIntegral h (g p) x = _
    unfold C4c1.shiftIntegral
    rw [intervalIntegral.integral_of_le hh]
  rw [e]
  exact hI.measurable

theorem measurable_iterShift {X : Type*} [MeasurableSpace X] {g : X → ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hg : Measurable (Function.uncurry g)) (k : ℕ) :
    Measurable (Function.uncurry fun p => C4c2.iterShift h k (g p)) := by
  induction k with
  | zero => simpa [C4c2.iterShift] using hg
  | succ k ih =>
    simp only [C4c2.iterShift_succ]
    exact measurable_shiftIntegral hh ih

/-- `∂^m` commutes with `I_h^k` (smooth case). -/
theorem iteratedDeriv_iterShift_comm (h : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (m k : ℕ) :
    iteratedDeriv m (C4c2.iterShift h k ψ) = C4c2.iterShift h k (iteratedDeriv m ψ) := by
  induction k with
  | zero => simp [C4c2.iterShift]
  | succ k ih =>
    rw [C4c2.iterShift_succ, C4c2.iterShift_succ,
      C4e7.iteratedDeriv_shiftIntegral h (C4c2.contDiff_iterShift h k hψ) m, ih]

/-- **`hGm` discharged**: joint measurability of `(p,u) ↦ ∂^m Φ_p u` suffices. -/
theorem measurable_iteratedDeriv_iterShift {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ} {h : ℝ}
    (hh : 0 ≤ h) (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (m k : ℕ)
    (hmeas : Measurable (Function.uncurry fun p u => iteratedDeriv m (Φ p) u)) :
    Measurable (Function.uncurry fun p u => iteratedDeriv m (C4c2.iterShift h k (Φ p)) u) := by
  have e : (fun p u => iteratedDeriv m (C4c2.iterShift h k (Φ p)) u) =
      fun p => C4c2.iterShift h k (iteratedDeriv m (Φ p)) := by
    funext p u
    rw [iteratedDeriv_iterShift_comm h (hΦ p) m k]
  rw [e]
  exact measurable_iterShift hh (g := fun p => iteratedDeriv m (Φ p)) hmeas k

/-- **C4e7's `hint` from plain uniform data** (support, bound, joint measurability of `∂^m Φ`). -/
theorem hint_full {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν]
    {E : X × ℝ → ℂ} {h a b : ℝ} (hh : 0 ≤ h) (m k : ℕ) {Φ : X → ℝ → ℝ}
    (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p u, u ∉ Icc a b → Φ p u = 0)
    {M : ℝ} (hM : ∀ p x, |iteratedDeriv m (Φ p) x| ≤ M)
    (hmeas : Measurable (Function.uncurry fun p u => iteratedDeriv m (Φ p) u))
    (hE : IntegrableOn E (Prod.snd ⁻¹' Icc (a - (k + 1) * h) b) ν) (hEm : AEStronglyMeasurable E ν) :
    Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (C4c2.iterShift h k (Φ z.1.1)) (z.1.2 + z.2) : ℝ) : ℂ))
      (ν.prod (volume.restrict (Ioc 0 h))) :=
  C4e10.hint_of_uniform hh m k hΦ hsupp hM hE hEm
    (C4e10.aestronglyMeasurable_shift_of_measurable
      (g := fun p u => iteratedDeriv m (C4c2.iterShift h k (Φ p)) u)
      (measurable_iteratedDeriv_iterShift hh hΦ m k hmeas))

end C4e11
end C4e11part


/-! # C4e12: C4e7's forward-difference vanishing for a concrete, shift-closed test class (UNCHECKED draft).
`testClass m`: smooth in `u` for each parameter, support in SOME interval `Icc a b` uniform in `p`, uniform bound on
`∂^m Φ_p`, joint measurability of `(p,u) ↦ ∂^m Φ_p u`. Closed under all shifts (support moves to `Icc (a-t) (b-t)`).
Needs `E` integrable on every slab `Prod.snd ⁻¹' Icc A B`. -/
section C4e12part
open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e12

variable {X : Type*} [MeasurableSpace X]

def testClass (X : Type*) [MeasurableSpace X] (m : ℕ) : Set (X → ℝ → ℝ) :=
  {Φ | (∀ p, ContDiff ℝ ∞ (Φ p)) ∧ (∃ a b : ℝ, ∀ p u, u ∉ Icc a b → Φ p u = 0) ∧
       (∃ M : ℝ, ∀ p x, |iteratedDeriv m (Φ p) x| ≤ M) ∧
       Measurable (Function.uncurry fun p u => iteratedDeriv m (Φ p) u)}

lemma shift_mem {m : ℕ} {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ testClass X m) (t : ℝ) :
    (fun p u => Φ p (u + t)) ∈ testClass X m := by
  obtain ⟨hs, ⟨a, b, hab⟩, ⟨M, hM⟩, hme⟩ := hΦ
  refine ⟨fun p => (hs p).comp (contDiff_id.add contDiff_const),
    ⟨a - t, b - t, fun p u hu => hab p (u + t) ?_⟩, ⟨M, fun p x => ?_⟩, ?_⟩
  · intro hmem; apply hu; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · rw [iteratedDeriv_comp_add_const]; exact hM p (x + t)
  · have e : (Function.uncurry fun p u => iteratedDeriv m (fun u => Φ p (u + t)) u) =
        (Function.uncurry fun p u => iteratedDeriv m (Φ p) u) ∘ (fun q : X × ℝ => (q.1, q.2 + t)) := by
      funext q
      simp only [Function.uncurry, Function.comp, iteratedDeriv_comp_add_const]
    rw [e]
    first
      | exact hme.comp (measurable_fst.prodMk (measurable_snd.add_const t))
      | exact hme.comp (measurable_fst.prod_mk (measurable_snd.add_const t))

/-- **Forward-difference vanishing on the concrete class**: C4e7.integral_fwdDiff_eq_zero with every
integrability hint discharged by C4e11.hint_full. -/
theorem integral_fwdDiff_eq_zero_testClass {ν : Measure (X × ℝ)} [SFinite ν] {E : X × ℝ → ℂ} {h : ℝ}
    (hh : 0 ≤ h) (m : ℕ)
    (hE : ∀ A B : ℝ, IntegrableOn E (Prod.snd ⁻¹' Icc A B) ν) (hEm : AEStronglyMeasurable E ν)
    (hzero : ∀ Φ ∈ testClass X m, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0)
    {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ testClass X m) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0 :=
  C4e7.integral_fwdDiff_eq_zero hh m (fun Ψ hΨ => hΨ.1) (fun Ψ hΨ t _ => shift_mem hΨ t)
    (fun k Ψ hΨ => by
      obtain ⟨hs, ⟨a, b, hab⟩, ⟨M, hM⟩, hme⟩ := hΨ
      exact C4e11.hint_full hh m k hs hab hM hme (hE _ _) hEm)
    hzero hΦ

end C4e12
end C4e12part


section C4e13part
open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e13

/-- **Forward-difference vanishing on a shift-closed subclass** of `C4e12.testClass`: only the
pairing on the subclass `S` needs to vanish (S2 gives vanishing on shear tensor tests only). -/
theorem integral_fwdDiff_eq_zero_of_subclass {X : Type*} [MeasurableSpace X]
    {ν : Measure (X × ℝ)} [SFinite ν] {E : X × ℝ → ℂ} {h : ℝ}
    (hh : 0 ≤ h) (m : ℕ) {S : Set (X → ℝ → ℝ)} (hSsub : S ⊆ C4e12.testClass X m)
    (hStr : ∀ Φ ∈ S, ∀ t : ℝ, (fun p u => Φ p (u + t)) ∈ S)
    (hE : ∀ A B : ℝ, IntegrableOn E (Prod.snd ⁻¹' Icc A B) ν) (hEm : AEStronglyMeasurable E ν)
    (hzero : ∀ Φ ∈ S, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0)
    {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ S) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0 :=
  C4e7.integral_fwdDiff_eq_zero hh m (fun Ψ hΨ => (hSsub hΨ).1) (fun Ψ hΨ t _ => hStr Ψ hΨ t)
    (fun k Ψ hΨ => by
      obtain ⟨hs, ⟨a, b, hab⟩, ⟨M, hM⟩, hme⟩ := hSsub hΨ
      exact C4e11.hint_full hh m k hs hab hM hme (hE _ _) hEm)
    hzero hΦ

/-- Shear tensor test: original-coordinate tensor test `t0(x0) t1(x1)` written in `(a, u)` with
`x0 = a - u`, `x1 = a + u`. -/
def shear (t0 t1 : ℝ → ℝ) : ℝ → ℝ → ℝ := fun a u => t0 (a - u) * t1 (a + u)

/-- A `u`-shifted shear tensor test is again a shear tensor test (with shifted factors). -/
lemma shear_shift (t0 t1 : ℝ → ℝ) (t : ℝ) :
    (fun a u => shear t0 t1 a (u + t)) = shear (fun x => t0 (x - t)) (fun x => t1 (x + t)) := by
  funext a u
  show t0 (a - (u + t)) * t1 (a + (u + t)) = t0 (a - u - t) * t1 (a + u + t)
  rw [show a - (u + t) = a - u - t by ring, show a + (u + t) = a + u + t by ring]

lemma contDiff_shear {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1) (a : ℝ) :
    ContDiff ℝ ∞ (shear t0 t1 a) :=
  (h0.comp (contDiff_const.sub contDiff_id)).mul (h1.comp (contDiff_const.add contDiff_id))

/-- Uniform `u`-support of a shear tensor test (independent of `a`). -/
lemma shear_eq_zero_of_notMem {t0 t1 : ℝ → ℝ} {R : ℝ}
    (h0 : ∀ x, x ∉ Icc (-R) R → t0 x = 0) (h1 : ∀ x, x ∉ Icc (-R) R → t1 x = 0)
    (a u : ℝ) (hu : u ∉ Icc (-R) R) : shear t0 t1 a u = 0 := by
  by_cases A : a - u ∈ Icc (-R) R
  · have B : a + u ∉ Icc (-R) R := by
      intro hB; apply hu
      exact ⟨by linarith [A.1, A.2, hB.1, hB.2], by linarith [A.1, A.2, hB.1, hB.2]⟩
    simp only [shear, h1 _ B, mul_zero]
  · simp only [shear, h0 _ A, zero_mul]

/-- Factor class: smooth, vanishing off some `Icc (-R) R`. Closed under translation. -/
def factorClass : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → f x = 0}

lemma factorClass_shift {f : ℝ → ℝ} (hf : f ∈ factorClass) (t : ℝ) :
    (fun x => f (x + t)) ∈ factorClass := by
  obtain ⟨hs, R, hR⟩ := hf
  refine ⟨hs.comp (contDiff_id.add contDiff_const), R + |t|, fun x hx => hR _ ?_⟩
  intro hmem; apply hx
  constructor
  · linarith [hmem.1, hmem.2, neg_abs_le t, le_abs_self t]
  · linarith [hmem.1, hmem.2, neg_abs_le t, le_abs_self t]

lemma factorClass_shift_sub {f : ℝ → ℝ} (hf : f ∈ factorClass) (t : ℝ) :
    (fun x => f (x - t)) ∈ factorClass := by
  simpa only [sub_eq_add_neg] using factorClass_shift hf (-t)

/-- Shear tensor tests built from the factor class. -/
def shearClass : Set (ℝ → ℝ → ℝ) :=
  {Φ | ∃ t0 ∈ factorClass, ∃ t1 ∈ factorClass, Φ = shear t0 t1}

/-- The shear class is closed under every `u`-shift (hypothesis `hStr` of the subclass theorem). -/
lemma shearClass_shift {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ shearClass) (t : ℝ) :
    (fun a u => Φ a (u + t)) ∈ shearClass := by
  obtain ⟨t0, h0, t1, h1, rfl⟩ := hΦ
  exact ⟨_, factorClass_shift_sub h0 t, _, factorClass_shift h1 t, shear_shift t0 t1 t⟩

/-- Smoothness and uniform `u`-support parts of `shearClass ⊆ C4e12.testClass ℝ m`
(the uniform derivative bound and joint measurability are the remaining parts). -/
lemma shearClass_smooth_support {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ shearClass) :
    (∀ p, ContDiff ℝ ∞ (Φ p)) ∧ (∃ a b : ℝ, ∀ p u, u ∉ Icc a b → Φ p u = 0) := by
  obtain ⟨t0, ⟨s0, R0, hR0⟩, t1, ⟨s1, R1, hR1⟩, rfl⟩ := hΦ
  refine ⟨contDiff_shear s0 s1, -(max R0 R1), max R0 R1, fun p u hu => ?_⟩
  apply shear_eq_zero_of_notMem (R := max R0 R1) _ _ p u hu
  · intro x hx; apply hR0; intro hm; apply hx
    exact ⟨by linarith [hm.1, le_max_left R0 R1], by linarith [hm.2, le_max_left R0 R1]⟩
  · intro x hx; apply hR1; intro hm; apply hx
    exact ⟨by linarith [hm.1, le_max_right R0 R1], by linarith [hm.2, le_max_right R0 R1]⟩

/-! ### C4e14: uniform bound and joint continuity of `∂^m_u shear` (last two conjuncts of testClass) -/

lemma factorClass_deriv {f : ℝ → ℝ} (hf : f ∈ factorClass) : deriv f ∈ factorClass := by
  obtain ⟨hs, R, hR⟩ := hf
  refine ⟨(contDiff_infty_iff_deriv.1 hs).2, R, fun x hx => ?_⟩
  have hopen : IsOpen (Icc (-R) R)ᶜ := isClosed_Icc.isOpen_compl
  have hev : f =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy using hR y hy
  rw [hev.deriv_eq]; simp

lemma factorClass_neg {f : ℝ → ℝ} (hf : f ∈ factorClass) : (fun x => -f x) ∈ factorClass := by
  obtain ⟨hs, R, hR⟩ := hf
  exact ⟨hs.neg, R, fun x hx => by simp [hR x hx]⟩

lemma factorClass_bdd {f : ℝ → ℝ} (hf : f ∈ factorClass) : ∃ C, ∀ x, |f x| ≤ C := by
  obtain ⟨hs, R, hR⟩ := hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · have := hC x hx; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
  · rw [hR x hx, abs_zero]; exact le_max_right _ _

lemma deriv_shear {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a : ℝ) :
    deriv (shear f g a) = fun u => shear (fun x => -deriv f x) g a u + shear f (deriv g) a u := by
  funext u
  have h1 : HasDerivAt (fun u => f (a - u)) (-deriv f (a - u)) u := by
    have := (hf (a - u)).hasDerivAt.comp u ((hasDerivAt_id u).const_sub a)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun u => g (a + u)) (deriv g (a + u)) u := by
    have := (hg (a + u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add a)
    simpa [Function.comp_def] using this
  have hd : HasDerivAt (fun u => f (a - u) * g (a + u))
      (-deriv f (a - u) * g (a + u) + f (a - u) * deriv g (a + u)) u := h1.mul h2
  rw [show shear f g a = fun u => f (a - u) * g (a + u) from rfl, hd.deriv]
  simp only [shear]
  try ring

lemma iteratedDeriv_add' {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun u => F u + G u) x = iteratedDeriv m F x + iteratedDeriv m G x := by
  have hF' : ContDiff ℝ m F := contDiff_infty.1 hF m
  have hG' : ContDiff ℝ m G := contDiff_infty.1 hG m
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun u => F u + G u) = F + G from rfl]
  first
    | rw [iteratedFDeriv_add_apply hF'.contDiffAt hG'.contDiffAt]; first | rfl | simp
    | rw [iteratedFDeriv_add_apply hF' hG']; first | rfl | simp
    | rw [iteratedFDeriv_add hF' hG']; first | rfl | simp

/-- Joint continuity and a uniform bound for `(a, u) ↦ ∂^m_u shear t0 t1 a u`. -/
lemma shear_iteratedDeriv_cont_bdd (m : ℕ) : ∀ f ∈ factorClass, ∀ g ∈ factorClass,
    Continuous (Function.uncurry fun a u => iteratedDeriv m (shear f g a) u) ∧
      ∃ M, ∀ a u, |iteratedDeriv m (shear f g a) u| ≤ M := by
  induction m with
  | zero =>
    intro f hf g hg
    simp only [iteratedDeriv_zero]
    obtain ⟨Cf, hCf⟩ := factorClass_bdd hf
    obtain ⟨Cg, hCg⟩ := factorClass_bdd hg
    refine ⟨?_, Cf * Cg, fun a u => ?_⟩
    · change Continuous fun q : ℝ × ℝ => f (q.1 - q.2) * g (q.1 + q.2)
      exact (hf.1.continuous.comp (continuous_fst.sub continuous_snd)).mul
        (hg.1.continuous.comp (continuous_fst.add continuous_snd))
    · simp only [shear, abs_mul]
      exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) (le_trans (abs_nonneg _) (hCf 0))
  | succ m ih =>
    intro f hf g hg
    have hf' := factorClass_neg (factorClass_deriv hf)
    have hg' := factorClass_deriv hg
    have e : ∀ a u, iteratedDeriv (m + 1) (shear f g a) u =
        iteratedDeriv m (shear (fun x => -deriv f x) g a) u + iteratedDeriv m (shear f (deriv g) a) u := by
      intro a u
      rw [iteratedDeriv_succ', deriv_shear (contDiff_infty_iff_deriv.1 hf.1).1
        (contDiff_infty_iff_deriv.1 hg.1).1 a]
      exact iteratedDeriv_add' (contDiff_shear hf'.1 hg.1 a) (contDiff_shear hf.1 hg'.1 a) m u
    obtain ⟨c1, M1, hM1⟩ := ih _ hf' _ hg
    obtain ⟨c2, M2, hM2⟩ := ih _ hf _ hg'
    refine ⟨?_, M1 + M2, fun a u => ?_⟩
    · have : (Function.uncurry fun a u => iteratedDeriv (m + 1) (shear f g a) u) =
          (Function.uncurry fun a u => iteratedDeriv m (shear (fun x => -deriv f x) g a) u) +
          (Function.uncurry fun a u => iteratedDeriv m (shear f (deriv g) a) u) := by
        funext q; exact e q.1 q.2
      rw [this]; exact c1.add c2
    · rw [e]; exact le_trans (abs_add_le _ _) (add_le_add (hM1 a u) (hM2 a u))

/-- **Shear tensor tests are in the concrete test class** (all four conjuncts). -/
theorem shearClass_subset_testClass (m : ℕ) : shearClass ⊆ C4e12.testClass ℝ m := by
  intro Φ hΦ
  obtain ⟨hs, hsupp⟩ := shearClass_smooth_support hΦ
  obtain ⟨t0, h0, t1, h1, rfl⟩ := hΦ
  obtain ⟨hc, M, hM⟩ := shear_iteratedDeriv_cont_bdd m t0 h0 t1 h1
  exact ⟨hs, hsupp, ⟨M, hM⟩, hc.measurable⟩

/-- C4e13.integral_fwdDiff_eq_zero_of_subclass specialised to the shear tensor tests. -/
theorem integral_fwdDiff_eq_zero_shear {ν : Measure (ℝ × ℝ)} [SFinite ν] {E : ℝ × ℝ → ℂ} {h : ℝ}
    (hh : 0 ≤ h) (m : ℕ)
    (hE : ∀ A B : ℝ, IntegrableOn E (Prod.snd ⁻¹' Icc A B) ν) (hEm : AEStronglyMeasurable E ν)
    (hzero : ∀ Φ ∈ shearClass, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0)
    {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ shearClass) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0 :=
  integral_fwdDiff_eq_zero_of_subclass hh m (shearClass_subset_testClass m)
    (fun Ψ hΨ t => shearClass_shift hΨ t) hE hEm hzero hΦ

end C4e13
end C4e13part


/-! ## C4e14 (shear change of variables), unchanged -/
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

/-! ## C4e15 (truncation in the parameter), unchanged -/
section C4e15part
open MeasureTheory Set

namespace C4e15

variable {X : Type*} [MeasurableSpace X]

lemma iteratedDeriv_zero_fun (n : ℕ) (x : ℝ) : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  rw [iteratedDeriv_const]
  split_ifs <;> rfl

/-- Pairing with the truncated kernel equals pairing with the kernel, for tests vanishing off `s`. -/
theorem integral_indicator_eq {ν : Measure (X × ℝ)} {E : X × ℝ → ℂ} {s : Set X}
    {Ψ : X → ℝ → ℝ} (hΨ : ∀ p, p ∉ s → ∀ u, Ψ p u = 0) (m : ℕ) :
    ∫ q, (Prod.fst ⁻¹' s).indicator E q * ((iteratedDeriv m (Ψ q.1) q.2 : ℝ) : ℂ) ∂ν
      = ∫ q, E q * ((iteratedDeriv m (Ψ q.1) q.2 : ℝ) : ℂ) ∂ν := by
  congr 1
  funext q
  by_cases hq : q.1 ∈ s
  · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' s from hq)]
  · have h0 : Ψ q.1 = fun _ => 0 := funext (hΨ q.1 hq)
    rw [h0, iteratedDeriv_zero_fun]
    simp

/-- Slab integrability of the truncated kernel from integrability on `s × [A, B]`. -/
theorem integrableOn_slab_indicator {ν : Measure (X × ℝ)} {E : X × ℝ → ℂ} {s : Set X}
    (hs : MeasurableSet s) {A B : ℝ}
    (hE : IntegrableOn E (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' Icc A B) ν) :
    IntegrableOn ((Prod.fst ⁻¹' s).indicator E) (Prod.snd ⁻¹' Icc A B) ν := by
  have hs' : MeasurableSet (Prod.fst ⁻¹' s : Set (X × ℝ)) := hs.preimage measurable_fst
  rw [IntegrableOn, integrable_indicator_iff hs', IntegrableOn, Measure.restrict_restrict hs']
  exact hE

/-- Measurability survives the truncation. -/
theorem aestronglyMeasurable_indicator {ν : Measure (X × ℝ)} {E : X × ℝ → ℂ} {s : Set X}
    (hs : MeasurableSet s) (hEm : AEStronglyMeasurable E ν) :
    AEStronglyMeasurable ((Prod.fst ⁻¹' s).indicator E) ν :=
  hEm.indicator (hs.preimage measurable_fst)

/-- Tests vanishing for parameters outside `s`. -/
def paramSupp (s : Set X) : Set (X → ℝ → ℝ) := {Φ | ∀ p, p ∉ s → ∀ u, Φ p u = 0}

/-- `paramSupp s` is closed under every `u`-shift. -/
lemma paramSupp_shift {s : Set X} {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ paramSupp s) (t : ℝ) :
    (fun p u => Φ p (u + t)) ∈ paramSupp s := by
  show ∀ p, p ∉ s → ∀ u, Φ p (u + t) = 0
  exact fun p hp u => (show ∀ p, p ∉ s → ∀ u, Φ p u = 0 from hΦ) p hp (u + t)

/-- A shear tensor test with factors vanishing off `[-R, R]` vanishes for `a ∉ [-R, R]`. -/
lemma shear_paramSupp {t0 t1 : ℝ → ℝ} {R : ℝ}
    (h0 : ∀ x, x ∉ Icc (-R) R → t0 x = 0) (h1 : ∀ x, x ∉ Icc (-R) R → t1 x = 0) :
    (fun a u => t0 (a - u) * t1 (a + u)) ∈ paramSupp (Icc (-R) R) := by
  show ∀ a, a ∉ Icc (-R) R → ∀ u, t0 (a - u) * t1 (a + u) = 0
  intro a ha u
  by_cases A : a - u ∈ Icc (-R) R
  · have B : a + u ∉ Icc (-R) R := by
      intro hB; apply ha
      exact ⟨by linarith [A.1, hB.1], by linarith [A.2, hB.2]⟩
    simp only [h1 _ B, mul_zero]
  · simp only [h0 _ A, zero_mul]

end C4e15
end C4e15part

/-! ## C4e16: forward-difference vanishing for a kernel that is only integrable on boxes

Combines C4e13 (subclass theorem, shear tests), C4e15 (truncation `1_{|a| ≤ R} · E`, shift-closed class
`paramSupp`). The slab-integrability hypothesis is replaced by integrability on the boxes
`[-R, R] × [A, B]`, which local integrability gives. -/
section C4e16part
open MeasureTheory Set
namespace C4e16

lemma fwdDiff_iterate_zero (h : ℝ) :
    ∀ n : ℕ, (C4c2.fwdDiff h)^[n] (fun _ : ℝ => (0 : ℝ)) = fun _ => 0
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', fwdDiff_iterate_zero h n]
    funext x
    simp [C4c2.fwdDiff]

/-- **Local forward-difference vanishing.** For shear tensor tests vanishing for parameters `a ∉ [-R, R]`
(every shear test with factors supported in `[-R, R]` is one, `C4e15.shear_paramSupp`), a kernel `E`
integrable on the boxes `[-R, R] × [A, B]` whose `m`-th derivative pairing vanishes on that class also
pairs to zero with the `m`-th forward difference. -/
theorem integral_fwdDiff_eq_zero_shear_local {E : ℝ × ℝ → ℂ} {h R : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hE : ∀ A B : ℝ, IntegrableOn E (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B))
    (hEm : AEStronglyMeasurable E volume)
    (hzero : ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0)
    {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Icc (-R) R)) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) = 0 := by
  have hs : MeasurableSet (Icc (-R) R) := measurableSet_Icc
  have key := C4e13.integral_fwdDiff_eq_zero_of_subclass (ν := (volume : Measure (ℝ × ℝ)))
    (E := (Prod.fst ⁻¹' Icc (-R) R).indicator E) hh m
    (S := C4e13.shearClass ∩ C4e15.paramSupp (Icc (-R) R))
    (fun Ψ hΨ => C4e13.shearClass_subset_testClass m hΨ.1)
    (fun Ψ hΨ t => ⟨C4e13.shearClass_shift hΨ.1 t, C4e15.paramSupp_shift hΨ.2 t⟩)
    (fun A B => C4e15.integrableOn_slab_indicator hs (hE A B))
    (C4e15.aestronglyMeasurable_indicator hs hEm)
    (fun Ψ hΨ => by
      rw [C4e15.integral_indicator_eq
        (show ∀ p, p ∉ Icc (-R) R → ∀ u, Ψ p u = 0 from hΨ.2) m]
      exact hzero Ψ hΨ)
    hΦ
  refine Eq.trans ?_ key
  congr 1
  funext q
  by_cases hq : q.1 ∈ Icc (-R) R
  · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' Icc (-R) R from hq)]
  · have h0 : Φ q.1 = fun _ => 0 :=
      funext ((show ∀ p, p ∉ Icc (-R) R → ∀ u, Φ p u = 0 from hΦ.2) q.1 hq)
    rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' Icc (-R) R from hq), h0, fwdDiff_iterate_zero]
    simp

end C4e16
end C4e16part

#print axioms C4e7.iteratedDeriv_shiftIntegral
#print axioms C4e7.integral_iteratedDeriv_iterShift_eq_zero
#print axioms C4e7.integral_fwdDiff_eq_zero
#print axioms C4e10.abs_iteratedDeriv_iterShift_le
#print axioms C4e10.iteratedDeriv_iterShift_eq_zero_of_notMem
#print axioms C4e10.hint_of_uniform
#print axioms C4e10.aestronglyMeasurable_shift_of_measurable
#print axioms C4e11.measurable_iterShift
#print axioms C4e11.measurable_iteratedDeriv_iterShift
#print axioms C4e11.hint_full
#print axioms C4e12.shift_mem
#print axioms C4e12.integral_fwdDiff_eq_zero_testClass
#print axioms C4e13.integral_fwdDiff_eq_zero_of_subclass
#print axioms C4e13.shear_shift
#print axioms C4e13.shearClass_shift
#print axioms C4e13.shearClass_smooth_support
#print axioms C4e13.shearClass_subset_testClass
#print axioms C4e13.integral_fwdDiff_eq_zero_shear
#print axioms C4e14.map_shearE
#print axioms C4e14.integral_comp_shear
#print axioms C4e14.integrable_comp_shear
#print axioms C4e14.shear_pairing_eq_zero
#print axioms C4e15.integral_indicator_eq
#print axioms C4e15.integrableOn_slab_indicator
#print axioms C4e15.aestronglyMeasurable_indicator
#print axioms C4e15.paramSupp_shift
#print axioms C4e15.shear_paramSupp
#print axioms C4e16.integral_fwdDiff_eq_zero_shear_local

/-! # C4e20: iterated summation by parts in `u` on `ℝ × ℝ` for a locally integrable kernel

Standalone, pure Mathlib. For `E : ℝ × ℝ → ℂ` locally integrable and `Ψ : ℝ × ℝ → ℝ` continuous with compact
support, with `w = (0, h)`:
  `∫ E · (Δ_w^m Ψ) = ∫ (D_{-w}^m E) · Ψ`,
where `Δ_w Ψ q = Ψ (q + w) - Ψ q` and `D_{-w} F q = F (q - w) - F q`.
Integrability of every intermediate product is derived (class `Good`: integrable against every continuous
compactly supported test; closed under `D_{-w}`), so no local integrability of shifted kernels is needed. -/

open MeasureTheory

namespace C4e20

/-- Forward difference in the second variable, step `h`. -/
def fwdU (h : ℝ) (Ψ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => Ψ (q + ((0 : ℝ), h)) - Ψ q

/-- Backward difference of the kernel in the second variable, step `h`. -/
def bshift (h : ℝ) (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun q => F (q + ((0 : ℝ), -h)) - F q

/-- `F` is integrable against every continuous compactly supported real test. -/
def Good (F : ℝ × ℝ → ℂ) : Prop :=
  ∀ Ψ : ℝ × ℝ → ℝ, Continuous Ψ → HasCompactSupport Ψ →
    Integrable (fun q : ℝ × ℝ => F q * ((Ψ q : ℝ) : ℂ))

theorem fwdU_apply (h : ℝ) (Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    fwdU h Ψ q = Ψ (q.1, q.2 + h) - Ψ q := by
  simp only [fwdU]
  congr 2
  ext <;> simp

theorem good_of_locallyIntegrable {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) : Good E := by
  intro Ψ hc hcs
  have hc' : Continuous (fun q : ℝ × ℝ => ((Ψ q : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hc
  have hcs' : HasCompactSupport (fun q : ℝ × ℝ => ((Ψ q : ℝ) : ℂ)) :=
    hcs.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have := hE.integrable_smul_right_of_hasCompactSupport hc' hcs'
  simpa only [smul_eq_mul] using this

theorem continuous_shift {Ψ : ℝ × ℝ → ℝ} (hc : Continuous Ψ) (v : ℝ × ℝ) :
    Continuous (fun q => Ψ (q + v)) := hc.comp (continuous_add_const v)

theorem hasCompactSupport_shift {Ψ : ℝ × ℝ → ℝ} (hcs : HasCompactSupport Ψ) (v : ℝ × ℝ) :
    HasCompactSupport (fun q => Ψ (q + v)) :=
  hcs.comp_homeomorph (Homeomorph.addRight v)

theorem continuous_fwdU {Ψ : ℝ × ℝ → ℝ} (hc : Continuous Ψ) (h : ℝ) : Continuous (fwdU h Ψ) :=
  (continuous_shift hc _).sub hc

theorem hasCompactSupport_fwdU {Ψ : ℝ × ℝ → ℝ} (hcs : HasCompactSupport Ψ) (h : ℝ) :
    HasCompactSupport (fwdU h Ψ) := by
  have := (hasCompactSupport_shift hcs ((0 : ℝ), h)).sub hcs
  have e : fwdU h Ψ = (fun q => Ψ (q + ((0 : ℝ), h))) - Ψ := rfl
  rw [e]
  exact this

/-- The shifted kernel `F (q - w)` is integrable against tests, given `Good F`. -/
theorem integrable_shifted {F : ℝ × ℝ → ℂ} (hF : Good F) (h : ℝ) {Ψ : ℝ × ℝ → ℝ}
    (hc : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    Integrable (fun q : ℝ × ℝ => F (q + ((0 : ℝ), -h)) * ((Ψ q : ℝ) : ℂ)) := by
  have h1 := hF _ (continuous_shift hc ((0 : ℝ), h)) (hasCompactSupport_shift hcs ((0 : ℝ), h))
  have h2 := h1.comp_add_right ((0 : ℝ), -h)
  have e : ∀ q : ℝ × ℝ, q + ((0 : ℝ), -h) + ((0 : ℝ), h) = q := by
    intro q; ext <;> simp
  simpa only [e] using h2

theorem good_bshift {F : ℝ × ℝ → ℂ} (hF : Good F) (h : ℝ) : Good (bshift h F) := by
  intro Ψ hc hcs
  have := (integrable_shifted hF h hc hcs).sub (hF Ψ hc hcs)
  refine this.congr (ae_of_all _ fun q => ?_)
  simp only [bshift, Pi.sub_apply]
  ring

theorem good_iter {F : ℝ × ℝ → ℂ} (hF : Good F) (h : ℝ) (m : ℕ) : Good ((bshift h)^[m] F) := by
  induction m with
  | zero => simpa using hF
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact good_bshift ih h

/-- One step of summation by parts. -/
theorem integral_mul_fwdU {F : ℝ × ℝ → ℂ} (hF : Good F) (h : ℝ) {Ψ : ℝ × ℝ → ℝ}
    (hc : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    ∫ q : ℝ × ℝ, F q * ((fwdU h Ψ q : ℝ) : ℂ) = ∫ q : ℝ × ℝ, bshift h F q * ((Ψ q : ℝ) : ℂ) := by
  have i1 := hF _ (continuous_shift hc ((0 : ℝ), h)) (hasCompactSupport_shift hcs ((0 : ℝ), h))
  have i2 := hF Ψ hc hcs
  have i3 := integrable_shifted hF h hc hcs
  have shift : ∫ q : ℝ × ℝ, F q * ((Ψ (q + ((0 : ℝ), h)) : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, F (q + ((0 : ℝ), -h)) * ((Ψ q : ℝ) : ℂ) := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ)))
      (fun q : ℝ × ℝ => F q * ((Ψ (q + ((0 : ℝ), h)) : ℝ) : ℂ)) ((0 : ℝ), -h)]
    have e : ∀ q : ℝ × ℝ, q + ((0 : ℝ), -h) + ((0 : ℝ), h) = q := by
      intro q; ext <;> simp
    simp only [e]
  calc ∫ q : ℝ × ℝ, F q * ((fwdU h Ψ q : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, (F q * ((Ψ (q + ((0 : ℝ), h)) : ℝ) : ℂ) - F q * ((Ψ q : ℝ) : ℂ)) := by
        congr 1; funext q; simp only [fwdU]; push_cast; ring
    _ = (∫ q : ℝ × ℝ, F q * ((Ψ (q + ((0 : ℝ), h)) : ℝ) : ℂ)) - ∫ q : ℝ × ℝ, F q * ((Ψ q : ℝ) : ℂ) :=
        integral_sub i1 i2
    _ = (∫ q : ℝ × ℝ, F (q + ((0 : ℝ), -h)) * ((Ψ q : ℝ) : ℂ)) - ∫ q : ℝ × ℝ, F q * ((Ψ q : ℝ) : ℂ) := by
        rw [shift]
    _ = ∫ q : ℝ × ℝ, bshift h F q * ((Ψ q : ℝ) : ℂ) := by
        rw [← integral_sub i3 i2]
        congr 1; funext q; simp only [bshift]; ring

/-- Iterated summation by parts, for any `Good` kernel. -/
theorem integral_mul_iter_fwdU (h : ℝ) (m : ℕ) :
    ∀ (F : ℝ × ℝ → ℂ) (Ψ : ℝ × ℝ → ℝ), Good F → Continuous Ψ → HasCompactSupport Ψ →
      ∫ q : ℝ × ℝ, F q * (((fwdU h)^[m] Ψ q : ℝ) : ℂ)
        = ∫ q : ℝ × ℝ, (bshift h)^[m] F q * ((Ψ q : ℝ) : ℂ) := by
  induction m with
  | zero => intro F Ψ _ _ _; simp
  | succ m ih =>
    intro F Ψ hF hc hcs
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      ih F (fwdU h Ψ) hF (continuous_fwdU hc h) (hasCompactSupport_fwdU hcs h)]
    exact integral_mul_fwdU (good_iter hF h m) h hc hcs

/-- Main statement: locally integrable kernel. -/
theorem integral_mul_iter_fwdU_of_locallyIntegrable {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E)
    (h : ℝ) (m : ℕ) {Ψ : ℝ × ℝ → ℝ} (hc : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    ∫ q : ℝ × ℝ, E q * (((fwdU h)^[m] Ψ q : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, (bshift h)^[m] E q * ((Ψ q : ℝ) : ℂ) :=
  integral_mul_iter_fwdU h m E Ψ (good_of_locallyIntegrable hE) hc hcs

/-- Corollary: if the left side vanishes for every test, `D_{-w}^m E` pairs to zero with every test. -/
theorem pairing_iter_bshift_eq_zero {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (h : ℝ) (m : ℕ)
    (hzero : ∀ Ψ : ℝ × ℝ → ℝ, Continuous Ψ → HasCompactSupport Ψ →
      ∫ q : ℝ × ℝ, E q * (((fwdU h)^[m] Ψ q : ℝ) : ℂ) = 0)
    {Ψ : ℝ × ℝ → ℝ} (hc : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    ∫ q : ℝ × ℝ, (bshift h)^[m] E q * ((Ψ q : ℝ) : ℂ) = 0 := by
  rw [← integral_mul_iter_fwdU_of_locallyIntegrable hE h m hc hcs]
  exact hzero Ψ hc hcs

end C4e20


/-! ## Section C4e21: shifted and differenced kernels stay locally integrable; vanishing pairing ⇒ `D^m E = 0` a.e. -/

namespace C4e21
open C4e20

theorem locallyIntegrable_shift {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (v : ℝ × ℝ) :
    LocallyIntegrable (fun q => E (q + v)) := by
  rw [locallyIntegrable_iff] at hE ⊢
  intro K hK
  have himg : (fun x : ℝ × ℝ => x + -v) ⁻¹' K = (fun x : ℝ × ℝ => x + v) '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨x + -v, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hK' : IsCompact ((fun x : ℝ × ℝ => x + -v) ⁻¹' K) := by
    rw [himg]
    exact hK.image (continuous_add_const v)
  have hint := hE _ hK'
  have e := (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) v).integrableOn_comp_preimage
    (measurableEmbedding_addRight v) (f := E) (s := (fun x : ℝ × ℝ => x + -v) ⁻¹' K)
  have hpre : (fun x : ℝ × ℝ => x + v) ⁻¹' ((fun x : ℝ × ℝ => x + -v) ⁻¹' K) = K := by
    ext x
    simp
  rw [hpre] at e
  exact e.2 hint

theorem locallyIntegrable_bshift {F : ℝ × ℝ → ℂ} (hF : LocallyIntegrable F) (h : ℝ) :
    LocallyIntegrable (bshift h F) := by
  have := (locallyIntegrable_shift hF ((0 : ℝ), -h)).sub hF
  have e : bshift h F = (fun q => F (q + ((0 : ℝ), -h))) - F := rfl
  rw [e]
  exact this

theorem locallyIntegrable_iter {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (h : ℝ) (m : ℕ) :
    LocallyIntegrable ((bshift h)^[m] E) := by
  induction m with
  | zero => simpa using hE
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact locallyIntegrable_bshift ih h

/-- Plan step 4: if `E` pairs to zero with `Δ_w^m Ψ` for every continuous compactly supported `Ψ`,
then `D_{-w}^m E = 0` almost everywhere. -/
theorem iter_bshift_ae_eq_zero {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (h : ℝ) (m : ℕ)
    (hzero : ∀ Ψ : ℝ × ℝ → ℝ, Continuous Ψ → HasCompactSupport Ψ →
      ∫ q : ℝ × ℝ, E q * (((fwdU h)^[m] Ψ q : ℝ) : ℂ) = 0) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), (bshift h)^[m] E q = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (locallyIntegrable_iter hE h m) ?_
  intro g hg hgs
  have := pairing_iter_bshift_eq_zero hE h m hzero hg.continuous hgs
  rw [← this]
  congr 1
  funext q
  rw [Complex.real_smul, mul_comm]

end C4e21

#print axioms C4e20.integral_mul_iter_fwdU_of_locallyIntegrable
#print axioms C4e20.pairing_iter_bshift_eq_zero
#print axioms C4e21.locallyIntegrable_shift
#print axioms C4e21.locallyIntegrable_iter
#print axioms C4e21.iter_bshift_ae_eq_zero


/-! ## Section C4e22: bridge to the curried form `(C4c2.fwdDiff h)^[m] (Φ q.1) q.2` used by C4e16 -/


namespace C4e22
open C4e20

theorem fwdU_uncurry (h : ℝ) (Φ : ℝ → ℝ → ℝ) :
    fwdU h (Function.uncurry Φ) = Function.uncurry (fun a => C4c2.fwdDiff h (Φ a)) := by
  funext q
  rw [fwdU_apply]
  rfl

theorem iter_fwdU_uncurry (h : ℝ) (m : ℕ) :
    ∀ (Φ : ℝ → ℝ → ℝ) (q : ℝ × ℝ),
      (fwdU h)^[m] (Function.uncurry Φ) q = (C4c2.fwdDiff h)^[m] (Φ q.1) q.2 := by
  induction m with
  | zero => intro Φ q; rfl
  | succ m ih =>
    intro Φ q
    rw [Function.iterate_succ_apply, fwdU_uncurry, ih, Function.iterate_succ_apply]

/-- C4e16's conclusion form, moved onto the kernel: for `E` locally integrable and `Φ` with continuous,
compactly supported uncurried form, `∫ E · Δ_h^m Φ = ∫ (D_{-h}^m E) · Φ`. -/
theorem integral_iter_fwdDiff_eq {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (h : ℝ) (m : ℕ)
    {Φ : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry Φ))
    (hcs : HasCompactSupport (Function.uncurry Φ)) :
    ∫ q : ℝ × ℝ, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, (bshift h)^[m] E q * ((Φ q.1 q.2 : ℝ) : ℂ) := by
  have := integral_mul_iter_fwdU_of_locallyIntegrable hE h m hc hcs
  simp only [iter_fwdU_uncurry] at this
  exact this

end C4e22

#print axioms C4e22.iter_fwdU_uncurry
#print axioms C4e22.integral_iter_fwdDiff_eq


/-! ## Section C4e23: shear tests are admissible for C4e20, and the C4e16 vanishing moves onto `D_{-h}^m E` -/

namespace C4e23
open C4e20

/-- The uncurried form of a shear tensor test is continuous. -/
lemma continuous_uncurry_shear {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ C4e13.shearClass) :
    Continuous (Function.uncurry Φ) := by
  obtain ⟨t0, h0, t1, h1, rfl⟩ := hΦ
  have c0 : Continuous t0 := h0.1.continuous
  have c1 : Continuous t1 := h1.1.continuous
  show Continuous (fun q : ℝ × ℝ => t0 (q.1 - q.2) * t1 (q.1 + q.2))
  exact (c0.comp (continuous_fst.sub continuous_snd)).mul (c1.comp (continuous_fst.add continuous_snd))

/-- The uncurried form of a shear tensor test has compact support. -/
lemma hasCompactSupport_uncurry_shear {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ C4e13.shearClass) :
    HasCompactSupport (Function.uncurry Φ) := by
  obtain ⟨t0, ⟨_, R0, hR0⟩, t1, ⟨_, R1, hR1⟩, rfl⟩ := hΦ
  refine HasCompactSupport.intro (K := Set.Icc (-(R0 + R1)) (R0 + R1) ×ˢ Set.Icc (-(R0 + R1)) (R0 + R1))
    (isCompact_Icc.prod isCompact_Icc) ?_
  intro q hq
  show t0 (q.1 - q.2) * t1 (q.1 + q.2) = 0
  by_contra hne
  have a0 : q.1 - q.2 ∈ Set.Icc (-R0) R0 := by
    by_contra hx
    exact hne (by rw [hR0 _ hx, zero_mul])
  have a1 : q.1 + q.2 ∈ Set.Icc (-R1) R1 := by
    by_contra hx
    exact hne (by rw [hR1 _ hx, mul_zero])
  apply hq
  rw [Set.mem_Icc] at a0 a1
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a0.1, a0.2, a1.1, a1.2]

/-- For a locally integrable kernel, C4e16's derivative-pairing hypothesis on the truncated shear class
gives vanishing of the pairing of `D_{-h}^m E` with every test of that class. -/
theorem integral_iter_bshift_eq_zero_shear {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) {h R : ℝ}
    (hh : 0 ≤ h) (m : ℕ)
    (hzero : ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0)
    {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R)) :
    ∫ q : ℝ × ℝ, (bshift h)^[m] E q * ((Φ q.1 q.2 : ℝ) : ℂ) = 0 := by
  rw [← C4e22.integral_iter_fwdDiff_eq hE h m (continuous_uncurry_shear hΦ.1)
    (hasCompactSupport_uncurry_shear hΦ.1)]
  refine C4e16.integral_fwdDiff_eq_zero_shear_local hh m (fun A B => ?_) hE.aestronglyMeasurable hzero hΦ
  have hK : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc A B) := isCompact_Icc.prod isCompact_Icc
  rw [← Set.prod_eq]
  exact hE.integrableOn_isCompact hK

end C4e23

#print axioms C4e23.continuous_uncurry_shear
#print axioms C4e23.hasCompactSupport_uncurry_shear
#print axioms C4e23.integral_iter_bshift_eq_zero_shear
