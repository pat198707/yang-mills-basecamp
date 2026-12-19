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

#print axioms C4e7.iteratedDeriv_shiftIntegral
#print axioms C4e7.integral_iteratedDeriv_iterShift_eq_zero
#print axioms C4e7.integral_fwdDiff_eq_zero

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

#print axioms C4e10.abs_iteratedDeriv_iterShift_le
#print axioms C4e10.iteratedDeriv_iterShift_eq_zero_of_notMem
#print axioms C4e10.hint_of_uniform
#print axioms C4e10.aestronglyMeasurable_shift_of_measurable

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

#print axioms C4e11.measurable_iterShift
#print axioms C4e11.measurable_iteratedDeriv_iterShift
#print axioms C4e11.hint_full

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

#print axioms C4e12.shift_mem
#print axioms C4e12.integral_fwdDiff_eq_zero_testClass
