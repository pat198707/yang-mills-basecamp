import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# Yang–Mills basecamp, camps 2 and 2.5: the R2 reduction plus identification lemmas

This file has the form of a Left to Solve *reduction* of the Yang–Mills existence-and-mass-gap
statement (`wpc-yang-mills-existence-and-mass-gap`), so the upstream checker (lint and kernel)
can compile it against the official statement module. It is **not** submitted anywhere. It is
the working copy that carries everything proved after the submitted reduction R2:

* the R2 reduction itself (same two hypotheses `H1`, `H2` and the same `main` as `Camp1/R2.lean`);
* identification lemmas (camp 2.5 in the README) for the analytic continuation of a reconstructed hierarchy:
  `q7_n1_continuation_eq` (n = 1 from Wightman data), `q41_n1_euclid_unique`,
  `q41_n2_euclid_unique` (n ≤ 2 from Euclidean data) and `q42_euclid_unique` (every n);
  partial n = 2 boundary-value steps (sections Q8…);
* **camp 2.5**: candidate sub-reductions of `H2` as plain theorems (`q9_R1_main`,
  `q9b_R1v2_main`): `H2` follows from a growth hypothesis (A) on the continuation plus an
  analytic step (B). (A) is still OPEN;
* bounded spectral projections (section B2).

Section names (Q7, Q8, Q9, Q41, Q42, Q9b, B2) are the work-item labels from the project notes.

## R2 hypotheses
* `H1` (existence + clustering, the OPEN CORE): every simple gauge group has a regular Wilson
  family, an ordered continuum limit and a hierarchy `T` with `Properties`, curvature field
  content, a stress tensor and a nonzero trace vector `φ_trace(f) Ω`; for that same `T`, uniform
  clustering in Euclidean time with one rate `m > 0`, correlations smeared against continuous
  compactly supported tests in strictly time-ordered negative-time / positive-time configurations,
  shift `r ≥ 0` (no coinciding points); `K` may depend on labels and tests. An earlier draft stated
  clustering for EVERY hierarchy with `Properties`; that is stronger than needed and plausibly false,
  because `Properties` ties only the `none` mixture to the Wilson limit.
* `H2` (spectral form): clustering at rate `m` implies that every diagonal spectral measure,
  pushed forward by `time`, gives zero mass to `(0, m)`.

Proved inline: `simple_one_le_n` (a simple gauge group has `1 ≤ n`) and
`positive_energy_of_centered` (unique vacuum + nonzero trace vector give spectral mass at finite
positive energy). `projection_eq_zero_of_diagonal` / `projection_ne_zero_of_diagonal` turn
spectral-measure statements into the projection statements of `PositiveFiniteMassGap`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set

/-- A simple gauge group has `1 ≤ n` (for `n = 0` all matrices commute, so the algebra is abelian). -/
lemma simple_one_le_n (g : GaugeGroup) (hg : g.IsSimple) : 1 ≤ g.n := by
  obtain ⟨⟨X, _, Y, _, hXY⟩, _⟩ := hg
  by_contra h
  have h0 : g.n = 0 := by omega
  apply hXY
  have key : ∀ (m : ℕ), m = 0 → ∀ X Y : Matrix (Fin (m+1)) (Fin (m+1)) ℂ,
      X * Y - Y * X = 0 := by
    intro m hm
    subst hm
    intro X Y
    ext i j
    obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 0 := Fin.ext (by omega)
    simp [Matrix.mul_apply, mul_comm]
  exact key g.n h0 X Y

/-- The time coordinate on spacetime is continuous. -/
lemma time_continuous : Continuous time :=
  PiLp.continuous_apply 2 _ timeAxis

/-- The energy window `{0 < time p < c}` as a preimage of `Ioo 0 c`. -/
lemma energySet_eq (c : ℝ) : {p : Spacetime | 0 < time p ∧ time p < c} = time ⁻¹' Ioo 0 c := rfl

/-- The energy window `{0 < time p < c}` is measurable. -/
lemma energySet_measurable (c : ℝ) : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < c} := by
  rw [energySet_eq]; exact time_continuous.measurable measurableSet_Ioo

/-- If every diagonal spectral measure, pushed forward by `time`, gives zero mass to `(0, c)`,
then the spectral projection of the energy window `(0, c)` is zero. -/
lemma projection_eq_zero_of_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : ℝ)
    (h : ∀ ψ : H.carrier, (E.diagonal ψ).map time (Ioo 0 c) = 0) :
    E.projection {p | 0 < time p ∧ time p < c} = 0 := by
  have hS := energySet_measurable c
  set P := E.projection {p : Spacetime | 0 < time p ∧ time p < c} with hPdef
  have hidem : P.comp P = P := by rw [hPdef, E.intersection hS hS, Set.inter_self]
  have hadj : P.adjoint = P := E.selfAdjoint hS
  ext ψ
  have hmass : E.diagonal ψ {p : Spacetime | 0 < time p ∧ time p < c} = 0 := by
    have := h ψ
    rwa [Measure.map_apply time_continuous.measurable measurableSet_Ioo, ← energySet_eq] at this
  have hin : inner ℂ ψ (P ψ) = 0 := by
    rw [hPdef, ← E.diagonalIdentity hS ψ]
    simp [Measure.real, hmass]
  have hsq : inner ℂ (P ψ) (P ψ) = (0 : ℂ) := by
    calc inner ℂ (P ψ) (P ψ) = inner ℂ ψ (P.adjoint (P ψ)) :=
          (ContinuousLinearMap.adjoint_inner_right P ψ (P ψ)).symm
      _ = inner ℂ ψ ((P.comp P) ψ) := by rw [hadj]; rfl
      _ = inner ℂ ψ (P ψ) := by rw [hidem]
      _ = 0 := hin
  simpa using inner_self_eq_zero.mp hsq

/-- If one diagonal spectral measure gives positive mass to `(0, c)` after pushing forward by
`time`, then the spectral projection of the energy window `(0, c)` is nonzero. -/
lemma projection_ne_zero_of_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : ℝ)
    (ψ : H.carrier) (h : (E.diagonal ψ).map time (Ioo 0 c) ≠ 0) :
    E.projection {p | 0 < time p ∧ time p < c} ≠ 0 := by
  intro hP
  apply h
  have hS := energySet_measurable c
  rw [Measure.map_apply time_continuous.measurable measurableSet_Ioo, ← energySet_eq]
  have hid := E.diagonalIdentity hS ψ
  rw [hP] at hid
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
  rw [Measure.real] at hid
  exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)

/-- The spatial projection of spacetime is continuous. -/
lemma spatial_continuous : Continuous spatial := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ _)

/-- The closed forward light cone is measurable. -/
lemma forwardCone_measurable : MeasurableSet forwardCone :=
  (isClosed_le spatial_continuous.norm time_continuous).measurableSet

/-- A point of the forward cone with nonpositive time is the origin. -/
lemma eq_zero_of_cone {p : Spacetime} (hpc : p ∈ forwardCone) (ht : time p ≤ 0) : p = 0 := by
  have hpc' : ‖spatial p‖ ≤ time p := hpc
  have hn : ‖spatial p‖ = 0 := le_antisymm (hpc'.trans ht) (norm_nonneg _)
  have ht0 : time p = 0 := le_antisymm ht (le_trans (norm_nonneg _) hpc')
  have hs0 : spatial p = 0 := norm_eq_zero.mp hn
  have hall : ∀ i : Axis, p i = 0 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · first
      | exact ht0
      | (simp only [time] at ht0; exact ht0)
      | (simp only [time, timeAxis] at ht0; simpa using ht0)
    · have := congrArg (fun v : Space => v j) hs0
      simpa [spatial] using this
  first
  | (ext i; simpa using hall i)
  | (apply PiLp.ext; intro i; simpa using hall i)

/-- Under W0 and a normalised vacuum and a normalised vacuum, a nonzero vector orthogonal to the
vacuum has spectral mass at some finite positive energy. -/
lemma positive_energy_of_centered {H : HilbertSpace} {L : FieldLabels} (θ : WightmanTheory H L)
    (hW : θ.W0) (hΩ : ‖θ.fields.vacuum.1‖ = 1) (ψ : H.carrier)
    (hc : inner ℂ θ.fields.vacuum.1 ψ = 0) (hψ : ψ ≠ 0) :
    ∃ cutoff : ℝ, 0 < cutoff ∧
      (θ.energyMomentum.diagonal ψ).map time (Ioo 0 cutoff) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hpos : ∀ c : ℝ, 0 < c → (θ.energyMomentum.diagonal ψ) (time ⁻¹' Ioo 0 c) = 0 := fun c hc' => by
    rw [← Measure.map_apply time_continuous.measurable measurableSet_Ioo]; exact hcon c hc'
  have hIoi : (θ.energyMomentum.diagonal ψ) (time ⁻¹' Ioi 0) = 0 := by
    have hU : time ⁻¹' Ioi (0:ℝ) = ⋃ n : ℕ, time ⁻¹' Ioo 0 ((n:ℝ) + 1) := by
      ext p
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_Ioo]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_gt (time p)
        exact ⟨n, h, by linarith⟩
      · rintro ⟨n, h, -⟩; exact h
    rw [hU]
    exact measure_iUnion_null fun n => hpos _ (by positivity)
  have hcone : (θ.energyMomentum.diagonal ψ) forwardConeᶜ = 0 := by
    have hid := θ.energyMomentum.diagonalIdentity forwardCone_measurable.compl ψ
    rw [hW.positiveEnergy] at hid
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
    rw [Measure.real] at hid
    exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)
  have hae : ∀ᵐ p ∂(θ.energyMomentum.diagonal ψ), p = 0 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (measure_union_null hcone hIoi)
    intro p hp
    by_contra hq
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage, mem_Ioi, not_lt] at hq
    exact hp (eq_zero_of_cone hq.1 hq.2)
  have hchar : ∀ x, charFun (θ.energyMomentum.diagonal ψ) x = charFun (θ.energyMomentum.diagonal ψ) 0 := by
    intro x
    simp only [charFun_apply]
    apply integral_congr_ae
    filter_upwards [hae] with p hp
    subst hp
    simp
  have hfix : ∀ x, θ.translations.operator x ψ = ψ := by
    intro x
    have hx := hW.spectralRepresentation ψ x
    have h0 := hW.spectralRepresentation ψ 0
    rw [θ.translations.identity] at h0
    have h1 : inner ℂ ψ (θ.translations.operator x ψ) = inner ℂ ψ ψ := by
      rw [← hx, hchar x, h0]; simp
    have h2 : inner ℂ (θ.translations.operator x ψ) (θ.translations.operator x ψ) =
        inner ℂ ψ ψ := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, θ.translations.unitary]
    have h3 : inner ℂ (θ.translations.operator x ψ) ψ = inner ℂ ψ ψ := by
      rw [← inner_conj_symm, h1, inner_conj_symm]
    have h4 : inner ℂ (θ.translations.operator x ψ - ψ) (θ.translations.operator x ψ - ψ) =
        (0 : ℂ) := by
      simp only [inner_sub_left, inner_sub_right]
      rw [h1, h2, h3]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)
  obtain ⟨s, hs⟩ := hW.uniqueVacuum ψ hfix
  rw [← hs, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at hc
  simp at hc
  exact hψ (by rw [← hs, hc, zero_smul])

/-- `H1`, existence and clustering for ONE hierarchy: existence (with a nonzero trace vector) and, for that same
hierarchy, uniform smeared clustering in Euclidean time with one common rate `m`
(constant `K` may depend on the vector). Existential, not universal: see the module header. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      (∃ f : YangMills.TestFunction,
        (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 ≠ 0) ∧
    ∃ m : ℝ, 0 < m ∧
    ∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
      Continuous f → HasCompactSupport f →
      tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
      Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
      ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
        ‖(∫ x : Points n, ∫ y : Points k,
            T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
          (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
          (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
          K * Real.exp (-m * r)

/-- Spectral-measure form: smeared clustering at rate `m` empties `(0, m)` in every diagonal measure. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order → ∀ m : ℝ, 0 < m →
    (∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
      Continuous f → HasCompactSupport f →
      tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
      Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
      ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
        ‖(∫ x : Points n, ∫ y : Points k,
            T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
          (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
          (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
          K * Real.exp (-m * r)) →
    ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0

/-- The reduction: `H1` and `H2` together imply the official Yang–Mills existence-and-mass-gap
statement (`main` of the statement module). -/
theorem main : H1 → H2 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro h1 h2 g hg
  obtain ⟨C, hC, order, ho, T, hP, hCur, hS, ⟨f, hf⟩, m, hm, hcl⟩ := h1 g hg
  have hgap := h2 g C order T hP m hm hcl
  obtain ⟨c, hc, hne⟩ := positive_energy_of_centered T.theory hP.reconstruction.wightman.w0
    hP.reconstruction.wightman.w1.domain.normalizedVacuum _ (hP.nonfree.centered f) hf
  exact ⟨C, hC, order, ho, T, hP, hCur, hS, m, c, hm, hc,
    projection_eq_zero_of_diagonal _ m hgap, projection_ne_zero_of_diagonal _ c _ hne⟩

/-- Auxiliary (not used by `main`): for n = 1 `Reconstructed.boundary` with
height 0 is an exact identity, no limit needed. -/
theorem n1_boundary_exact {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) (tests : Fin 1 → TestFunction) :
    (∫ x : Points 1, T.continuation v (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) =
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests := by
  have hcs : ∀ (r : ℝ) (x : Points 1), Hierarchy.complexShift r (fun _ => (0 : ℝ)) x =
      fun i => ((time (x.ofLp i) : ℝ) : ℂ) := by
    intro r x
    funext i
    first
    | (unfold Hierarchy.complexShift; simp)
    | (simp [Hierarchy.complexShift])
    | (show _ + _ = _; simp)
  have h := hR.boundary v (fun _ => 0) (Subsingleton.strictMono _) tests
  simp only [hcs] at h
  exact tendsto_const_nhds_iff.mp h

open Filter Topology in
/-- Auxiliary (not used by `main`): if the Wightman value is nonzero, the
smeared continuation integrand in `Reconstructed.boundary` is integrable for all small `r > 0`
(otherwise its Bochner integral is junk `0` frequently, contradicting the nonzero limit). -/
theorem integrable_of_boundary_ne_zero {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ)
    (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hne : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x : Points n =>
      T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) := by
  by_contra hc
  rw [Filter.not_eventually] at hc
  have hb := (hR.boundary v height hh tests).eventually_ne hne
  obtain ⟨r, hr1, hr2⟩ := (hc.and_eventually hb).exists
  exact hr2 (integral_undef hr1)

/-! Auxiliary lemmas (not used by `main`): slot additivity and the slot extension. -/

/-- Unfolding `FieldSystem.vector` on a cons list. -/
lemma vector_cons14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L)
    (a : L.carrier × TestFunction) (w : List (L.carrier × TestFunction)) :
    F.vector (a :: w) = F.field a.1 a.2 (F.vector w) := by
  first
  | rfl
  | simp [FieldSystem.vector]

/-- `FieldSystem.vector` is additive in one test slot `j` (the other slots fixed). -/
lemma vector_ofFn_add14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L) :
    ∀ (n : ℕ) (lab : Fin n → L.carrier) (t1 t2 t3 : Fin n → TestFunction) (j : Fin n),
      (∀ i, i ≠ j → t1 i = t3 i) → (∀ i, i ≠ j → t2 i = t3 i) → t3 j = t1 j + t2 j →
      F.vector (List.ofFn fun i => (lab i, t3 i)) =
        F.vector (List.ofFn fun i => (lab i, t1 i)) + F.vector (List.ofFn fun i => (lab i, t2 i)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ j; exact j.elim0
  | succ n ih =>
    intro lab t1 t2 t3 j h1 h2 h3
    simp only [List.ofFn_succ, vector_cons14]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have e1 : ∀ i : Fin n, t1 i.succ = t3 i.succ := fun i => h1 _ (Fin.succ_ne_zero i)
      have e2 : ∀ i : Fin n, t2 i.succ = t3 i.succ := fun i => h2 _ (Fin.succ_ne_zero i)
      simp only [e1, e2, h3, map_add, LinearMap.add_apply]
    · have hih : F.vector (List.ofFn fun i : Fin n => (lab i.succ, t3 i.succ)) =
          F.vector (List.ofFn fun i : Fin n => (lab i.succ, t1 i.succ)) +
            F.vector (List.ofFn fun i : Fin n => (lab i.succ, t2 i.succ)) :=
        ih (fun i => lab i.succ) (fun i => t1 i.succ) (fun i => t2 i.succ) (fun i => t3 i.succ) j'
          (fun i hi => h1 _ (fun h => hi (Fin.succ_injective _ h)))
          (fun i hi => h2 _ (fun h => hi (Fin.succ_injective _ h))) h3
      rw [h1 0 (Fin.succ_ne_zero j').symm, h2 0 (Fin.succ_ne_zero j').symm, hih, map_add]

/-- VERIFIED target: `vacuumExpectation` is additive in one test slot. -/
lemma vacuumExpectation_slot_add14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L)
    {n : ℕ} (lab : Fin n → L.carrier) (t1 t2 t3 : Fin n → TestFunction) (j : Fin n)
    (h1 : ∀ i, i ≠ j → t1 i = t3 i) (h2 : ∀ i, i ≠ j → t2 i = t3 i) (h3 : t3 j = t1 j + t2 j) :
    F.vacuumExpectation lab t3 = F.vacuumExpectation lab t1 + F.vacuumExpectation lab t2 := by
  unfold FieldSystem.vacuumExpectation
  rw [vector_ofFn_add14 F n lab t1 t2 t3 j h1 h2 h3, Submodule.coe_add, inner_add_right]

/-- The tensor test is additive in one slot `j` (the other slots fixed). -/
lemma tensorTest_slot_add14 {n : ℕ} (t1 t2 t3 : Fin n → TestFunction) (j : Fin n)
    (h1 : ∀ i, i ≠ j → t1 i = t3 i) (h2 : ∀ i, i ≠ j → t2 i = t3 i) (h3 : t3 j = t1 j + t2 j)
    (x : Points n) :
    Hierarchy.tensorTest t3 x = Hierarchy.tensorTest t1 x + Hierarchy.tensorTest t2 x := by
  unfold Hierarchy.tensorTest
  have e1 : ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t1 i (x.ofLp i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t3 i (x.ofLp i) :=
    Finset.prod_congr rfl fun i hi => by rw [h1 i (by simpa using hi)]
  have e2 : ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t2 i (x.ofLp i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t3 i (x.ofLp i) :=
    Finset.prod_congr rfl fun i hi => by rw [h2 i (by simpa using hi)]
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j,
    Fintype.prod_eq_mul_prod_compl j, e1, e2, h3]
  first
  | (rw [SchwartzMap.add_apply]; ring)
  | (simp only [SchwartzMap.add_apply]; ring)
  | (simp; ring)

open Filter Topology in
/-- Slot extension: if ONE test in slot `j` (others fixed) has nonzero Wightman value,
then the smeared continuation integrand is eventually integrable for EVERY test in slot `j`. -/
theorem integrable_slot_extension14 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ)
    (hh : StrictMono height) (tests tg : Fin n → TestFunction) (j : Fin n)
    (hoff : ∀ i, i ≠ j → tg i = tests i)
    (hne : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tg ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x : Points n =>
      T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) := by
  by_cases h0 : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests = 0
  · set s : Fin n → TestFunction := Function.update tests j (tests j + tg j) with hsdef
    have s1 : ∀ i, i ≠ j → tests i = s i := fun i hi => by simp [hsdef, Function.update_apply, hi]
    have s2 : ∀ i, i ≠ j → tg i = s i := fun i hi => by
      rw [hoff i hi]; simp [hsdef, Function.update_apply, hi]
    have s3 : s j = tests j + tg j := by simp [hsdef]
    have hs : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) s ≠ 0 := by
      rw [vacuumExpectation_slot_add14 _ _ tests tg s j s1 s2 s3, h0, zero_add]; exact hne
    filter_upwards [integrable_of_boundary_ne_zero T hR v height hh s hs,
      integrable_of_boundary_ne_zero T hR v height hh tg hne] with r is ig
    refine (is.sub ig).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    rw [tensorTest_slot_add14 tests tg s j s1 s2 s3 x]
    ring
  · exact integrable_of_boundary_ne_zero T hR v height hh tests h0


/-! ## Q7: n = 1 identification from Wightman data (glue to the statement).
The reduction lint allows no definitions other than `H1`..`H4`, so auxiliary objects appear as
existence lemmas. -/

/-- `Points 1` is measurably and measure-preservingly equivalent to `ℝ × Space` via (time, space). -/
theorem q7_points1_equiv : ∃ Φ : Points 1 ≃ᵐ ℝ × Space, MeasurePreserving Φ ∧
    ∀ x : Points 1, Φ x = (time (x.ofLp 0), spatial (x.ofLp 0)) := by
  let p1Iso : Points 1 ≃ₗᵢ[ℝ] Spacetime :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → Spacetime)).trans
        (LinearEquiv.funUnique (Fin 1) ℝ Spacetime)
      norm_map' := by
        intro x
        first
          | simp [PiLp.norm_eq_of_L2, LinearEquiv.funUnique]
          | (rw [PiLp.norm_eq_of_L2]; simp [LinearEquiv.funUnique, Real.sqrt_sq (norm_nonneg _)]) }
  have h0 : MeasurePreserving (p1Iso.toHomeomorph.toMeasurableEquiv) := p1Iso.measurePreserving
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  have hsa3 : ∀ i : Fin 3, (3 : Fin 4).succAbove i = i.castSucc := fun i => Fin.succAbove_last_apply i
  refine ⟨(p1Iso.toHomeomorph.toMeasurableEquiv).trans
    (((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))),
    h3.comp (h2.comp (h1.comp h0)), ?_⟩
  intro x
  refine Prod.ext rfl ?_
  first
    | (simp [spatial, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]
       first
         | (funext i; simp only [Fin.removeNth]; exact congrArg (x.ofLp 0).ofLp (Fin.succAbove_last_apply i))
         | (funext i; exact congrArg (x.ofLp 0).ofLp (hsa3 i))
         | (ext i; simp [Fin.removeNth, hsa3])
         | (ext i; rfl))
    | (ext i; simp [spatial, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
        Fin.removeNth, hsa3])
    | (ext i; exact congrArg (x.ofLp 0).ofLp (hsa3 i))

open scoped ContDiff in
/-- A smooth compactly supported function on `ℝ × Space` is a test function on spacetime. -/
theorem q7_pull_test (g0 : ℝ × Space → ℂ) (hg : ContDiff ℝ ∞ g0) (hc : HasCompactSupport g0) :
    ∃ φ : TestFunction, ∀ y : Spacetime, φ y = g0 (time y, spatial y) := by
  let ψlin : Spacetime ≃ₗ[ℝ] ℝ × Space :=
    { toFun := fun y => (time y, spatial y)
      invFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => p.2.ofLp i) p.1)
      map_add' := fun a b => Prod.ext (by simp [time]) (by ext i; simp [spatial])
      map_smul' := fun c a => Prod.ext (by simp [time]) (by ext i; simp [spatial])
      left_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · first
            | (simp only [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, spatial, timeAxis, Fin.snoc])
            | (simp [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
        · simp [time, spatial]
      right_inv := fun p => Prod.ext (by
          first
            | (simp only [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, timeAxis, Fin.snoc])
            | (simp [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _))
        (by ext i; simp [spatial]) }
  let ψL : Spacetime ≃L[ℝ] ℝ × Space := ψlin.toContinuousLinearEquiv
  exact ⟨HasCompactSupport.toSchwartzMap (f := g0 ∘ ψL) (hc.comp_homeomorph ψL.toHomeomorph)
    (hg.comp ψL.contDiff), fun y => rfl⟩

open scoped ContDiff in
/-- Q7 glue: two reconstructed hierarchies with the same one-point Wightman data have the
same smeared real-time one-point continuation, against every C_c^∞ test on ℝ × Space. This is the
hypothesis `h` of the abstract uniqueness theorem `q7n1_n1_unique` for `F z s := T.continuation v (fun _ => z) (fun _ => s)`. -/
theorem q7_n1_smeared {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hW : ∀ tests : Fin 1 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (g0 : ℝ × Space → ℂ) (hg : ContDiff ℝ ∞ g0) (hc : HasCompactSupport g0) :
    ∫ p : ℝ × Space, T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p =
      ∫ p : ℝ × Space, T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p := by
  obtain ⟨Φ, hΦ, hΦx⟩ := q7_points1_equiv
  obtain ⟨φ, hφ⟩ := q7_pull_test g0 hg hc
  have key : ∀ (S : Hierarchy C) (w : Fin 1 → S.Tag) (x : Points 1),
      S.continuation w (fun i => ((time (x.ofLp i) : ℝ) : ℂ)) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest (fun _ => φ) x =
        (fun p : ℝ × Space => S.continuation w (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) := by
    intro S w x
    rw [hΦx x]
    have k1 : (fun i : Fin 1 => ((time (x.ofLp i) : ℝ) : ℂ)) = fun _ => ((time (x.ofLp 0) : ℝ) : ℂ) := by
      funext i
      first | rw [Subsingleton.elim i 0] | (fin_cases i; rfl)
    have k2 : Hierarchy.spatialPoints x = fun _ : Fin 1 => spatial (x.ofLp 0) := by
      funext i
      first | (rw [Subsingleton.elim i 0]; rfl) | (fin_cases i; rfl) | (simp [Hierarchy.spatialPoints])
    have k3 : Hierarchy.tensorTest (fun _ : Fin 1 => φ) x = g0 (time (x.ofLp 0), spatial (x.ofLp 0)) := by
      rw [← hφ]
      first | rfl | simp [Hierarchy.tensorTest] | (unfold Hierarchy.tensorTest; simp)
    rw [k1, k2, k3]
  calc ∫ p : ℝ × Space, T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p
      = ∫ x : Points 1, (fun p : ℝ × Space =>
          T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) :=
        (hΦ.integral_comp' _).symm
    _ = ∫ x : Points 1, T.continuation v (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest (fun _ => φ) x := by
        congr 1; funext x; exact (key T v x).symm
    _ = T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) (fun _ => φ) :=
        n1_boundary_exact T hR v (fun _ => φ)
    _ = T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) (fun _ => φ) :=
        hW _
    _ = ∫ x : Points 1, T'.continuation v' (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest (fun _ => φ) x :=
        (n1_boundary_exact T' hR' v' (fun _ => φ)).symm
    _ = ∫ x : Points 1, (fun p : ℝ × Space =>
          T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) := by
        congr 1; funext x; exact key T' v' x
    _ = ∫ p : ℝ × Space, T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p := by
        first
          | exact (hΦ.integral_comp' _).symm.symm
          | exact ((hΦ.integral_comp' (fun p : ℝ × Space =>
              T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p)).symm).symm
          | (refine Eq.symm ?_; exact (hΦ.integral_comp' _).symm)
          | (convert hΦ.integral_comp' (fun p : ℝ × Space =>
              T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) using 0)


/-! Q7 steps (a), (b): entire real-time slices and smooth Euclidean slices, n = 1. -/

/-- For n = 1, the continuation is entire in complex time at every fixed spatial point. -/
theorem q7_entire_slice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) (s : Space) :
    Differentiable ℂ (fun z : ℂ => T.continuation v (fun _ => z) (fun _ => s)) := by
  have htube : Hierarchy.orderedTube 1 = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    show StrictMono fun i => (z i).im
    intro i j hij
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hd : DifferentiableOn ℂ (fun z => T.continuation v z (fun _ => s)) Set.univ := by
    rw [← htube]; exact hR.analytic v (fun _ => s)
  have hd' : Differentiable ℂ (fun z : Fin 1 → ℂ => T.continuation v z (fun _ => s)) :=
    differentiableOn_univ.mp hd
  have hc : Differentiable ℂ (fun z : ℂ => (fun _ : Fin 1 => z)) :=
    differentiable_pi.mpr (fun _ => differentiable_id)
  exact hd'.comp hc

/-- Spacetime is continuously linearly equivalent to `ℝ × Space` via (time, space). -/
theorem q7_psiL : ∃ ψL : Spacetime ≃L[ℝ] ℝ × Space, ∀ y : Spacetime, ψL y = (time y, spatial y) := by
  let ψlin : Spacetime ≃ₗ[ℝ] ℝ × Space :=
    { toFun := fun y => (time y, spatial y)
      invFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => p.2.ofLp i) p.1)
      map_add' := fun a b => Prod.ext (by simp [time]) (by ext i; simp [spatial])
      map_smul' := fun c a => Prod.ext (by simp [time]) (by ext i; simp [spatial])
      left_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · first
            | (simp only [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, spatial, timeAxis, Fin.snoc])
            | (simp [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
        · simp [time, spatial]
      right_inv := fun p => Prod.ext (by
          first
            | (simp only [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, timeAxis, Fin.snoc])
            | (simp [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _))
        (by ext i; simp [spatial]) }
  exact ⟨ψlin.toContinuousLinearEquiv, fun y => rfl⟩

open scoped ContDiff in
/-- For n = 1, the continuation at Euclidean (imaginary) times is smooth jointly in time and space. -/
theorem q7_smooth_slice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) :
    ContDiff ℝ ∞ (fun p : ℝ × Space =>
      T.continuation v (fun _ => (p.1 : ℂ) * Complex.I) (fun _ => p.2)) := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let L : ℝ × Space → Points 1 := fun p => WithLp.toLp 2 (fun _ : Fin 1 => ψL.symm p)
  have hL : ContDiff ℝ ∞ L := by
    first
      | exact (contDiff_piLp 2).mpr (fun _ => ψL.symm.contDiff)
      | exact (contDiff_piLp (p := 2)).mpr (fun _ => ψL.symm.contDiff)
      | exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => Spacetime)).symm.contDiff).comp
          (contDiff_pi.mpr (fun _ => ψL.symm.contDiff))
  have hsm : ContDiff ℝ ∞ (T.correlation (some T.selected) v) := by
    refine contDiffOn_univ.mp ((hR.smooth (some T.selected) v).mono (fun x _ => ?_))
    show Function.Injective x.ofLp
    exact Function.injective_of_subsingleton _
  have heq : (fun p : ℝ × Space =>
      T.continuation v (fun _ => (p.1 : ℂ) * Complex.I) (fun _ => p.2)) =
      fun p => T.correlation (some T.selected) v (L p) := by
    funext p
    have hp := hψ (ψL.symm p)
    rw [ψL.apply_symm_apply] at hp
    have ht : time (ψL.symm p) = p.1 := (congrArg Prod.fst hp).symm
    have hs : spatial (ψL.symm p) = p.2 := (congrArg Prod.snd hp).symm
    have e1 : Hierarchy.imaginaryTimes (L p) = fun _ => (p.1 : ℂ) * Complex.I := by
      funext i
      show ((time ((L p).ofLp i) : ℝ) : ℂ) * Complex.I = _
      rw [show (L p).ofLp i = ψL.symm p from rfl, ht]
    have e2 : Hierarchy.spatialPoints (L p) = fun _ => p.2 := by
      funext i
      show spatial ((L p).ofLp i) = _
      rw [show (L p).ofLp i = ψL.symm p from rfl, hs]
    rw [← hR.root v (L p) (by
      intro i j hij
      exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)), e1, e2]
  rw [heq]
  exact hsm.comp hL

/-! Q7 step (c): the abstract n = 1 uniqueness argument, with helper defs inlined. -/
section Q7N1
open Filter Topology Complex
open scoped Nat ContDiff
/-- Taylor series of an entire slice at 0 converges to the slice. -/
theorem q7n1_slice_taylor (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (z : ℂ) (s : Space) :
    ∑' m, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m = G z s := by
  first
    | exact Complex.taylorSeries_eq_of_entire' 0 z (hG s)
    | exact Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) (hG s)

/-- Real derivatives of the real restriction of an entire function are the complex derivatives. -/
theorem q7n1_iteratedDeriv_ofReal_entire (f : ℂ → ℂ) (hf : Differentiable ℂ f) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f t) = fun t : ℝ => iteratedDeriv k f t := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) (t : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (hf.contDiff.differentiable_iteratedDeriv' k).differentiableAt.hasDerivAt
    exact hd.comp_ofReal.deriv

/-- Iterated time derivatives of a smooth function on `ℝ × Space` stay smooth. -/
theorem q7n1_param_iteratedDeriv_contDiff (S : ℝ × Space → ℂ) (hS : ContDiff ℝ ∞ S) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => iteratedDeriv k (fun t : ℝ => S (t, p.2)) p.1) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hS
  | succ k ih =>
    rw [contDiff_infty]
    intro N
    have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × Space) (t : ℝ) =>
        iteratedDeriv k (fun t : ℝ => S (t, p.2)) t) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hu' : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fun (p : ℝ × Space) (t : ℝ) =>
        iteratedDeriv k (fun t : ℝ => S (t, p.2)) t) := contDiff_infty.1 hu (N + 1)
    have h2 := hu'.fderiv (contDiff_fst (n := (N : WithTop ℕ∞)))
      (by first | exact le_of_eq (Nat.cast_succ N).symm | (push_cast; exact le_rfl) | norm_cast)
    have h3 := h2.clm_apply (contDiff_const (c := (1 : ℝ)))
    simp only [iteratedDeriv_succ]
    exact h3

/-- The Taylor coefficients at 0 of the slices depend continuously on the spatial point. -/
theorem q7n1_coeff_continuous (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (m : ℕ) :
    Continuous ((fun s => iteratedDeriv m (fun z => G z s) 0)) := by
  have hR := q7n1_param_iteratedDeriv_contDiff (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2) hS m
  have hRc : Continuous (fun s : Space => iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0) :=
    hR.continuous.comp (continuous_const.prodMk continuous_id)
  have hkey : ∀ s, iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0 = I ^ m * (iteratedDeriv m (fun z => G z s) 0) := by
    intro s
    have hgI : Differentiable ℂ (fun z => G (z * I) s) := (hG s).comp (differentiable_id.mul_const I)
    have h1 : iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0
        = iteratedDeriv m (fun z => G (z * I) s) ((0 : ℝ) : ℂ) :=
      congrFun (q7n1_iteratedDeriv_ofReal_entire (fun z => G (z * I) s) hgI m) 0
    have h2 : iteratedDeriv m (fun x => G (I * x) s) 0 = I ^ m * iteratedDeriv m (fun z => G z s) (I * 0) :=
      congrFun (iteratedDeriv_comp_const_mul (f := fun z => G z s) ((hG s).contDiff) I) 0
    have hfun : (fun z : ℂ => G (z * I) s) = fun x => G (I * x) s := by
      funext z; rw [mul_comm]
    rw [h1, Complex.ofReal_zero, hfun, h2, mul_zero]
    all_goals rfl
  have hI : (I ^ m : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have heq : (fun s => iteratedDeriv m (fun z => G z s) 0) = fun s => (I ^ m)⁻¹ * iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0 := by
    funext s
    rw [hkey s, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  rw [heq]
  exact continuous_const.mul hRc

/-- The sets of spatial points with Cauchy-type coefficient bounds of size `N` cover `Space`. -/
theorem q7n1_goodSet_cover (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ) :
    (⋃ N : ℕ, ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) = univ := by
  refine eq_univ_of_forall fun s => ?_
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hG s).continuous.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine mem_iUnion.2 ⟨N, fun m => ?_⟩
  have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
  have hf : (0 : ℝ) ≤ (m ! : ℝ) := by positivity
  calc ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ (m ! : ℝ) * C / ρ ^ m :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ (hG s).diffContOnCl hC
    _ ≤ (m ! : ℝ) * N / ρ ^ m := by
        apply div_le_div_of_nonneg_right _ hρm.le
        exact mul_le_mul_of_nonneg_left hN hf
    _ = N * (m ! : ℝ) / ρ ^ m := by ring

/-- Each set of spatial points with coefficient bound `N` is closed. -/
theorem q7n1_goodSet_closed (G : ℂ → Space → ℂ) (hc : ∀ m, Continuous ((fun s => iteratedDeriv m (fun z => G z s) 0))) (ρ : ℝ) (N : ℕ) :
    IsClosed (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_le (hc m).norm continuous_const

/-- By Baire, the union of the interiors of the coefficient-bound sets is dense. -/
theorem q7n1_good_dense (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (ρ : ℝ) (hρ : 0 < ρ) :
    Dense (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m}))) :=
  dense_iUnion_interior_of_closed (fun N => q7n1_goodSet_closed G (q7n1_coeff_continuous G hG hS) ρ N)
    (q7n1_goodSet_cover G hG ρ hρ)

/-- On a coefficient-bound set, the slice is uniformly bounded on the disc of radius `ρ / 2`. -/
theorem q7n1_bound_on_good (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ)
    (N : ℕ) (s : Space) (hs : s ∈ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) : ‖G z s‖ ≤ 2 * N := by
  have hterm : ∀ m : ℕ, ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
    intro m
    rw [sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hfp : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
    have hzm : ‖z‖ ^ m ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
    have hcm : ‖(iteratedDeriv m (fun z => G z s) 0)‖ ≤ N * (m ! : ℝ) / ρ ^ m := hs m
    have hNn : (0 : ℝ) ≤ N * (m ! : ℝ) / ρ ^ m := by positivity
    calc (m ! : ℝ)⁻¹ * ‖(iteratedDeriv m (fun z => G z s) 0)‖ * ‖z‖ ^ m
        ≤ (m ! : ℝ)⁻¹ * (N * (m ! : ℝ) / ρ ^ m) * (ρ / 2) ^ m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hcm (by positivity)) hzm (by positivity)
          positivity
      _ = (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
          rw [div_pow, one_div_pow]
          field_simp
  have hsum : Summable (fun m : ℕ => (N : ℝ) * ((1 : ℝ) / 2) ^ m) := summable_geometric_two.mul_left _
  have hsn : Summable (fun m : ℕ => ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖G z s‖ = ‖∑' m : ℕ, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ := by
        rw [q7n1_slice_taylor G hG z s]
    _ ≤ ∑' m : ℕ, ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' m : ℕ, (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
        first
          | exact hsn.tsum_le_tsum hterm hsum
          | exact tsum_le_tsum hterm hsn hsum
    _ = 2 * N := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- The real-time slice `(t, s) ↦ G t s` is measurable. -/
theorem q7n1_real_slice_measurable (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) :
    Measurable (fun p : ℝ × Space => G (p.1 : ℂ) p.2) := by
  have hc := q7n1_coeff_continuous G hG hS
  refine measurable_of_tendsto_metrizable
    (f := fun M (p : ℝ × Space) => ∑ m ∈ Finset.range M, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
    (fun M => ?_) ?_
  · apply Continuous.measurable
    exact continuous_finsetSum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)
  · rw [tendsto_pi_nhds]
    intro p
    have hs : HasSum (fun m : ℕ => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m) (G (p.1 : ℂ) p.2) := by
      have h0 := Complex.hasSum_taylorSeries_of_entire (hG p.2) 0 (p.1 : ℂ)
      simp only [smul_eq_mul] at h0
      have hterms : (fun m : ℕ => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
          = fun n : ℕ => (n ! : ℂ)⁻¹ * (((p.1 : ℂ) - 0) ^ n * iteratedDeriv n (fun z => G z p.2) 0) := by
        funext m
        ring
      rw [hterms]
      exact h0
    exact hs.tendsto_sum_nat

/-- A locally integrable function on an open set that integrates to zero against every smooth test
supported in the set vanishes almost everywhere there. -/
theorem q7n1_zero_ae_of_tests (f : ℝ × Space → ℂ) (U : Set (ℝ × Space)) (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U volume)
    (h : ∀ g : ℝ × Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U → ∫ p, g p • f p = 0) :
    ∀ᵐ p ∂volume, p ∈ U → f p = 0 := by
  first
    | exact hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf h
    | exact IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf h
    | exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf h

/-- An entire function vanishing on a real interval vanishes identically. -/
theorem q7n1_slice_zero_of_interval (g : ℂ → ℂ) (hg : Differentiable ℂ g) (a b : ℝ) (hab : a < b)
    (h : ∀ t : ℝ, a < t → t < b → g t = 0) : g = 0 := by
  have hA : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  have hmid : ((a + b) / 2 : ℝ) ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set c : ℂ := (((a + b) / 2 : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in 𝓝[≠] c, g z = 0 := by
    have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] ((a + b) / 2)) (𝓝[≠] c) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        first
          | (simp only [mem_compl_iff, mem_singleton_iff] at hx ⊢
             exact fun h' => hx (Complex.ofReal_injective h'))
          | simpa [c] using hx
    apply hT.frequently
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] ((a + b) / 2 : ℝ), g (x : ℂ) = 0 := by
      have hm : Ioo a b ∈ 𝓝[≠] ((a + b) / 2 : ℝ) := nhdsWithin_le_nhds (Ioo_mem_nhds hmid.1 hmid.2)
      filter_upwards [hm] with x hx using h x hx.1 hx.2
    exact hev.frequently
  funext z
  exact hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ c) hfreq
    (mem_univ z)

/-- Uniqueness for entire slices with smooth Euclidean restriction that agree on a real time interval
for a dense set of spatial points. -/
theorem q7n1_n1_unique_of_dense (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (D : Set Space) (hD : Dense D)
    (h : ∀ s ∈ D, ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, a < t → t < b → F t s = F' t s) : F = F' := by
  have hDz : ∀ s ∈ D, ∀ z, F z s = F' z s := by
    intro s hs z
    obtain ⟨a, b, hab, hz⟩ := h s hs
    have hd : Differentiable ℂ (fun z => F z s - F' z s) := (hF s).sub (hF' s)
    have h0 := q7n1_slice_zero_of_interval (fun z => F z s - F' z s) hd a b hab
      (fun t h1 h2 => by simp only [hz t h1 h2, sub_self])
    have h1 := congrFun h0 z
    simpa [sub_eq_zero] using h1
  have himag : ∀ (t : ℝ) (s : Space), F ((t : ℂ) * I) s = F' ((t : ℂ) * I) s := by
    intro t
    have hc : Continuous (fun s : Space => F ((t : ℂ) * I) s) :=
      hS.continuous.comp (continuous_const.prodMk continuous_id)
    have hc' : Continuous (fun s : Space => F' ((t : ℂ) * I) s) :=
      hS'.continuous.comp (continuous_const.prodMk continuous_id)
    intro s
    exact congrFun (Continuous.ext_on hD hc hc' (fun s hs => hDz s hs _)) s
  funext w s
  have hA : Differentiable ℂ (fun z => F (z * I) s) := (hF s).comp (differentiable_id.mul_const I)
  have hB : Differentiable ℂ (fun z => F' (z * I) s) := (hF' s).comp (differentiable_id.mul_const I)
  have hd : Differentiable ℂ (fun z => F (z * I) s - F' (z * I) s) := hA.sub hB
  have h0 := q7n1_slice_zero_of_interval (fun z => F (z * I) s - F' (z * I) s) hd 0 1 one_pos
    (fun t _ _ => by simp only [himag t s, sub_self])
  have h1 := congrFun h0 (-(w * I))
  have hw : -(w * I) * I = w := by
    first
      | rw [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
      | (ring_nf; simp [Complex.I_sq])
  simp only [Pi.zero_apply, sub_eq_zero, hw] at h1
  exact h1

/-- Termwise geometric bound for the Taylor series on a coefficient-bound set. -/
theorem q7n1_term_le (G : ℂ → Space → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (s : Space) (hs : s ∈ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m}))
    (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) (m : ℕ) :
    ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
  rw [sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hfp : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
  have hzm : ‖z‖ ^ m ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
  have hcm : ‖(iteratedDeriv m (fun z => G z s) 0)‖ ≤ N * (m ! : ℝ) / ρ ^ m := hs m
  have hNn : (0 : ℝ) ≤ N * (m ! : ℝ) / ρ ^ m := by positivity
  calc (m ! : ℝ)⁻¹ * ‖(iteratedDeriv m (fun z => G z s) 0)‖ * ‖z‖ ^ m
      ≤ (m ! : ℝ)⁻¹ * (N * (m ! : ℝ) / ρ ^ m) * (ρ / 2) ^ m := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hcm (by positivity)) hzm (by positivity)
        positivity
    _ = (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
        rw [div_pow, one_div_pow]
        field_simp

/-- Continuity of the real-time slice on `(-1, 1) ×` a coefficient-bound set. -/
theorem q7n1_cont_on_good (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (N : ℕ) :
    ContinuousOn (fun p : ℝ × Space => G (p.1 : ℂ) p.2) (Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) := by
  have hc := q7n1_coeff_continuous G hG hS
  have hu : Summable (fun m : ℕ => (N : ℝ) * ((1 : ℝ) / 2) ^ m) := summable_geometric_two.mul_left _
  have hb : ∀ (m : ℕ) (p : ℝ × Space), p ∈ Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}) →
      ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
    intro m p hp
    have ha : |p.1| < 1 := abs_lt.2 ⟨hp.1.1, hp.1.2⟩
    have hz : ‖(p.1 : ℂ)‖ ≤ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      first | linarith | (norm_num; linarith)
    exact q7n1_term_le G 2 two_pos N p.2 hp.2 (p.1 : ℂ) hz m
  have hT := tendstoUniformlyOn_tsum_nat
    (f := fun (m : ℕ) (p : ℝ × Space) => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m) hu hb
  have hpc : ∀ M : ℕ, ContinuousOn
      (fun p : ℝ × Space => ∑ m ∈ Finset.range M, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
      (Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) := fun M =>
    (continuous_finsetSum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)).continuousOn
  have hcont := hT.continuousOn (Filter.Eventually.of_forall hpc).frequently
  refine hcont.congr fun p _ => ?_
  exact (q7n1_slice_taylor G hG (p.1 : ℂ) p.2).symm

/-- Integrability of a continuous-on-`U` function times a test supported in `U`. -/
theorem q7n1_integrable_mul_of_tsupport (f : ℝ × Space → ℂ) (U : Set (ℝ × Space)) (hf : ContinuousOn f U)
    (g : ℝ × Space → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g) (hsub : tsupport g ⊆ U) :
    Integrable (fun p => f p * g p) := by
  have h1 : IntegrableOn (fun p => f p * g p) (tsupport g) :=
    ((hf.mono hsub).mul hg.continuousOn).integrableOn_compact hgc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  exact fun p hp => subset_tsupport g (fun h0 => hp (by simp only [h0, mul_zero]))

/-- Two families of entire slices with equal smeared real-time data agree on a dense set of spatial points. -/
theorem q7n1_n1_dense_agree (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × Space → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    ∃ D : Set Space, Dense D ∧ ∀ s ∈ D, ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, a < t → t < b → F t s = F' t s := by
  have hW1o : IsOpen (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))) := isOpen_iUnion fun _ => isOpen_interior
  refine ⟨(⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))) ∩ (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))),
    (q7n1_good_dense F hF hS 2 two_pos).inter_of_isOpen_left (q7n1_good_dense F' hF' hS' 2 two_pos) hW1o, ?_⟩
  rintro s ⟨hs1, hs2⟩
  obtain ⟨N, hN⟩ := mem_iUnion.1 hs1
  obtain ⟨N', hN'⟩ := mem_iUnion.1 hs2
  have hUo : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    isOpen_Ioo.prod (isOpen_interior.inter isOpen_interior)
  have hcF : ContinuousOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    (q7n1_cont_on_good F hF hS N).mono (prod_mono subset_rfl (fun x hx => interior_subset hx.1))
  have hcF' : ContinuousOn (fun p : ℝ × Space => F' (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    (q7n1_cont_on_good F' hF' hS' N').mono (prod_mono subset_rfl (fun x hx => interior_subset hx.2))
  have hcf : ContinuousOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) := hcF.sub hcF'
  have hae := q7n1_zero_ae_of_tests (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2) _ hUo
    (hcf.locallyIntegrableOn hUo.measurableSet) (by
      intro g hg hgc hsub
      have hgcd : ContDiff ℝ ∞ (fun p => ((g p : ℝ) : ℂ)) := by
        first
          | exact Complex.ofRealCLM.contDiff.comp hg
          | fun_prop
      have hgcc : HasCompactSupport (fun p => ((g p : ℝ) : ℂ)) := hgc.comp_left Complex.ofReal_zero
      have hts : tsupport (fun p => ((g p : ℝ) : ℂ)) ⊆ _ :=
        (tsupport_comp_subset Complex.ofReal_zero g).trans hsub
      have i1 := q7n1_integrable_mul_of_tsupport _ _ hcF _ hgcd.continuous hgcc hts
      have i2 := q7n1_integrable_mul_of_tsupport _ _ hcF' _ hgcd.continuous hgcc hts
      have heq := h _ hgcd hgcc
      have hfun : (fun p : ℝ × Space => g p • (F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2))
          = fun p => F (p.1 : ℂ) p.2 * ((g p : ℝ) : ℂ) - F' (p.1 : ℂ) p.2 * ((g p : ℝ) : ℂ) := by
        funext p
        rw [Complex.real_smul]
        ring
      rw [hfun, integral_sub i1 i2, heq, sub_self])
  have hz : EqOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2) 0
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) := by
    first
      | exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hUo.measurableSet).2 hae) hUo hcf
          continuousOn_const
  refine ⟨-1, 1, by norm_num, fun t ht1 ht2 => ?_⟩
  have h1 := hz (show ((t, s) : ℝ × Space) ∈ Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩
    interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m}))) from ⟨⟨ht1, ht2⟩, hN, hN'⟩)
  simpa [sub_eq_zero] using h1

/-- Abstract n = 1 uniqueness: entire slices with smooth Euclidean restriction and equal smeared
real-time data are equal. -/
theorem q7n1_n1_unique (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × Space → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    F = F' := by
  obtain ⟨D, hD, hDa⟩ := q7n1_n1_dense_agree F F' hF hF' hS hS' h
  exact q7n1_n1_unique_of_dense F F' hF hF' hS hS' D hD hDa

/-- Q7 conclusion for n = 1: two reconstructed hierarchies with the same one-point Wightman data
have the same analytic continuation, as a function of complex time and space. -/
theorem q7_n1_continuation_eq {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hW : ∀ tests : Fin 1 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s)) =
      (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s)) :=
  q7n1_n1_unique (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s))
    (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s))
    (fun s => q7_entire_slice T hR v s) (fun s => q7_entire_slice T' hR' v' s)
    (q7_smooth_slice T hR v) (q7_smooth_slice T' hR' v')
    (fun g0 hg hc => q7_n1_smeared T T' hR hR' v v' hW g0 hg hc)

end Q7N1


/-! ### Q8, step D1 for n = 2: shear coordinates ζ, w with z = (ζ - w, ζ + w).
Auxiliary lemmas (not part of the reduction's hypotheses). -/
section Q8D1

/-- Imaginary part of the first shear coordinate `ζ - w`. -/
theorem q8_shear_im0 (ζ w : ℂ) : (ζ + (![-1, 1] : Fin 2 → ℂ) 0 * w).im = ζ.im - w.im := by
  simp [sub_eq_add_neg]

/-- Imaginary part of the second shear coordinate `ζ + w`. -/
theorem q8_shear_im1 (ζ w : ℂ) : (ζ + (![-1, 1] : Fin 2 → ℂ) 1 * w).im = ζ.im + w.im := by
  simp

/-- `(ζ - w, ζ + w)` lies in `orderedTube 2` when `Im w > 0`. -/
theorem q8_mem_orderedTube2 (ζ w : ℂ) (hw : 0 < w.im) :
    (fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) ∈ Hierarchy.orderedTube 2 := by
  show StrictMono fun i : Fin 2 => (ζ + (![-1, 1] : Fin 2 → ℂ) i * w).im
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  show (ζ + (![-1, 1] : Fin 2 → ℂ) 0 * w).im < (ζ + (![-1, 1] : Fin 2 → ℂ) 1 * w).im
  rw [q8_shear_im0, q8_shear_im1]
  linarith

/-- The shear map is holomorphic in `ζ`. -/
theorem q8_shear_differentiable_zeta (w : ℂ) :
    Differentiable ℂ (fun ζ : ℂ => fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) :=
  differentiable_pi.2 fun i => differentiable_id.add (differentiable_const _)

/-- The shear map is holomorphic in `w`. -/
theorem q8_shear_differentiable_w (ζ : ℂ) :
    Differentiable ℂ (fun w : ℂ => fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) :=
  differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul differentiable_id)

/-- D1(a): for fixed `w` in the upper half plane and fixed spatial points, the n = 2 continuation is
ENTIRE in the centre variable `ζ`. -/
theorem q8_zeta_entire {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 2 → T.Tag) (s : Hierarchy.OPESpacePoints 2) (w : ℂ)
    (hw : 0 < w.im) :
    Differentiable ℂ (fun ζ : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s) := by
  have h : DifferentiableOn ℂ
      (fun ζ : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s) Set.univ :=
    (hR.analytic v s).comp (q8_shear_differentiable_zeta w).differentiableOn
      (fun ζ _ => q8_mem_orderedTube2 ζ w hw)
  exact differentiableOn_univ.mp h

/-- D1(b): for fixed `ζ` and spatial points, the n = 2 continuation is holomorphic in the relative
variable `w` on the upper half plane. -/
theorem q8_w_holomorphic {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 2 → T.Tag) (s : Hierarchy.OPESpacePoints 2) (ζ : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s)
      {w : ℂ | 0 < w.im} :=
  (hR.analytic v s).comp (q8_shear_differentiable_w ζ).differentiableOn
    (fun w hw => q8_mem_orderedTube2 ζ w hw)

/-- D1(c): the height (-1, 1) used with `Reconstructed.boundary` is admissible. -/
theorem q8_height_strictMono : StrictMono (![-1, 1] : Fin 2 → ℝ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  norm_num

/-- D1(d): along the height (-1, 1) the centre has zero imaginary part and the relative
variable has imaginary part `2 r` (so `r → 0+` is a pure one-variable boundary value in `w`). -/
theorem q8_complexShift_im (r : ℝ) (x : Hierarchy.OPEPoints 2) :
    (Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 0 +
      Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 1).im = 0 ∧
    (Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 1 -
      Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 0).im = 2 * r := by
  constructor
  · simp [Hierarchy.complexShift]
  · simp [Hierarchy.complexShift]; ring

end Q8D1

/-! ### Q8, step S5: Euclidean vanishing ⇒ vanishing on the whole n = 2 tube,
via two ONE-variable identity theorems in the shear coordinates (no several-variable identity
theorem needed). -/
section Q8S5
open Filter Topology

/-- Zeros on a vertical segment above `c` accumulate at `c`. -/
theorem q8_freq_vertical (f : ℂ → ℂ) (c : ℂ)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → f (c + (ρ : ℂ) * Complex.I) = 0) :
    ∃ᶠ z in 𝓝[≠] c, f z = 0 := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h3 : Tendsto (fun n : ℕ => c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 (c + ((0 : ℝ) : ℂ) * Complex.I)) :=
    (((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const Complex.I).const_add c
  have ht : Tendsto (fun n : ℕ => c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) atTop (𝓝[≠] c) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · convert h3 using 2
      simp
    · refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      show c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I ≠ c
      intro heq
      have h0 : (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I = 0 := by linear_combination heq
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hpos : (0 : ℝ) < 1 / n := div_pos one_pos hn'
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (Complex.ofReal_eq_zero.1 h) hpos.ne'
      · exact Complex.I_ne_zero h
  refine ht.frequently (Eventually.frequently (eventually_atTop.2 ⟨2, fun n hn => ?_⟩))
  show f (c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) = 0
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact h _ (div_pos one_pos hn') ((div_lt_one hn').2 (by exact_mod_cast (by omega : 1 < n)))

/-- S5: a function holomorphic on `orderedTube 2` that vanishes at all purely imaginary
(Euclidean) ordered points vanishes on the whole tube (stated in shear coordinates
z = (ζ - w, ζ + w); Euclidean points are exactly ζ, w ∈ iℝ, Im w > 0). -/
theorem q8_tube_zero (H : (Fin 2 → ℂ) → ℂ) (hH : DifferentiableOn ℂ H (Hierarchy.orderedTube 2))
    (h0 : ∀ ζ w : ℂ, ζ.re = 0 → w.re = 0 → 0 < w.im →
      H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0) :
    ∀ ζ w : ℂ, 0 < w.im → H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0 := by
  -- Step A: for imaginary `w`, the entire function of `ζ` vanishes on `iℝ`, hence everywhere.
  have hA : ∀ w : ℂ, w.re = 0 → 0 < w.im → ∀ ζ : ℂ,
      H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0 := by
    intro w hwre hwim
    have hd : DifferentiableOn ℂ
        (fun ζ : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) Set.univ :=
      hH.comp (q8_shear_differentiable_zeta w).differentiableOn
        (fun ζ _ => q8_mem_orderedTube2 ζ w hwim)
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
        (fun ζ : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) z = 0 :=
      q8_freq_vertical _ 0 (fun ρ _ _ => h0 _ w (by simp) hwre hwim)
    have hEq := (hd.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ 0) hfreq
    intro ζ
    exact hEq (Set.mem_univ ζ)
  -- Step B: for fixed `ζ`, the function of `w` on the upper half plane vanishes on `i(1, 2)`.
  intro ζ w hw
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ
      (fun w : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) {w : ℂ | 0 < w.im} :=
    hH.comp (q8_shear_differentiable_w ζ).differentiableOn
      (fun w hw => q8_mem_orderedTube2 ζ w hw)
  have hfreq : ∃ᶠ z in 𝓝[≠] Complex.I,
      (fun w : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) z = 0 := by
    refine q8_freq_vertical _ Complex.I (fun ρ hρ _ => hA _ ?_ ?_ ζ)
    · simp
    · simp <;> linarith
  have hconv : Convex ℝ {w : ℂ | 0 < w.im} := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.im := hx
    have hy' : 0 < y.im := hy
    show 0 < (a • x + b • y).im
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have h1 := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx'
      nlinarith [mul_nonneg hb hy'.le]
  have hEq := (hd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected (by simp) hfreq
  exact hEq hw

end Q8S5

/-! ### Q8, step S5′: at Euclidean ordered times the continuation is continuous in the
spatial points (via `root` + `smooth`), so an a.e.-in-space identity holds for every spatial point. -/
section Q8S5p
open Filter Topology MeasureTheory

/-- At Euclidean ordered times the continuation is continuous in the spatial points. -/
theorem q8_euclid_continuous {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (t : Fin n → ℝ) (ht : StrictMono t) :
    Continuous (fun s : Fin n → Space =>
      T.continuation v (fun i => (t i : ℂ) * Complex.I) s) := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let L : (Fin n → Space) → Points n :=
    fun s => WithLp.toLp 2 (fun i => ψL.symm (t i, s i))
  have hin : Continuous (fun s : Fin n → Space => fun i => ψL.symm (t i, s i)) :=
    continuous_pi (fun i => ψL.symm.continuous.comp
      (continuous_const.prodMk (continuous_apply i)))
  have hL : Continuous L := by
    first
      | exact (PiLp.continuous_toLp 2 (fun _ : Fin n => Spacetime)).comp hin
      | exact PiLp.continuous_toLp.comp hin
      | exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime)).symm.continuous.comp hin
  have hts : ∀ s i, time ((L s).ofLp i) = t i ∧ spatial ((L s).ofLp i) = s i := by
    intro s i
    have hp := hψ (ψL.symm (t i, s i))
    rw [ψL.apply_symm_apply] at hp
    exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  have hsep : ∀ s, L s ∈ (WilsonFamily.separated n : Set (Points n)) := by
    intro s
    show Function.Injective (L s).ofLp
    intro i j hij
    apply ht.injective
    rw [← (hts s i).1, ← (hts s j).1]
    exact congrArg time hij
  have heq : (fun s : Fin n → Space =>
      T.continuation v (fun i => (t i : ℂ) * Complex.I) s) =
      fun s => T.correlation (some T.selected) v (L s) := by
    funext s
    have e1 : Hierarchy.imaginaryTimes (L s) = fun i => (t i : ℂ) * Complex.I := by
      funext i
      show ((time ((L s).ofLp i) : ℝ) : ℂ) * Complex.I = _
      rw [(hts s i).1]
    have e2 : Hierarchy.spatialPoints (L s) = s := by
      funext i
      show spatial ((L s).ofLp i) = _
      rw [(hts s i).2]
    rw [← hR.root v (L s) (by
      intro i j hij
      show time ((L s).ofLp i) < time ((L s).ofLp j)
      rw [(hts s i).1, (hts s j).1]
      exact ht hij), e1, e2]
  rw [heq]
  exact (hR.smooth (some T.selected) v).continuousOn.comp_continuous hL hsep

/-- S5′: if two reconstructed hierarchies' continuations agree at Euclidean ordered times for
almost every spatial configuration, they agree for every spatial configuration. -/
theorem q8_euclid_ae_to_all {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (t : Fin n → ℝ) (ht : StrictMono t)
    (h : ∀ᵐ s : Fin n → Space, T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s) :
    ∀ s : Fin n → Space, T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s := by
  have hE := ((q8_euclid_continuous T hR v t ht).ae_eq_iff_eq volume
    (q8_euclid_continuous T' hR' v' t ht)).1 h
  exact fun s => congrFun hE s

end Q8S5p

/-! ### Q8, step S2: two reconstructed hierarchies with equal Wightman data have
smeared boundary values of their continuations whose difference tends to 0 (any n, any admissible
height, any tests); with integrability of both integrands this is the integral of the difference. -/
section Q8S2
open Filter Topology MeasureTheory

/-- Two reconstructed hierarchies with equal Wightman data: the difference of their smeared boundary
values tends to 0. -/
theorem q8_boundary_diff {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (height : Fin n → ℝ) (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hW : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
      T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r =>
      (∫ x : Points n, T.continuation v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) -
      ∫ x : Points n, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0) := by
  have h := (hR.boundary v height hh tests).sub (hR'.boundary v' height hh tests)
  rw [hW, sub_self] at h
  exact h

/-- Same as `q8_boundary_diff`, as the integral of the difference, given integrability. -/
theorem q8_boundary_diff_integrand {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (height : Fin n → ℝ) (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hW : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
      T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (hI : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Integrable (fun x : Points n => T.continuation v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) ∧
      Integrable (fun x : Points n => T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x)) :
    Tendsto (fun r => ∫ x : Points n,
      (T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x -
        T'.continuation v' (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x)) (𝓝[>] 0) (𝓝 0) := by
  refine (q8_boundary_diff T hR T' hR' v v' height hh tests hW).congr' ?_
  filter_upwards [hI] with r hr
  exact (integral_sub hr.1 hr.2).symm

end Q8S2

/-! ### Q8, step S4′ core. An entire function vanishing at almost every real point vanishes
everywhere; and the Fubini glue: a.e. (s, a) ⇒ a.e. s, all z. -/
section Q8S4p
open Filter Topology MeasureTheory

/-- An entire function vanishing at almost every real point vanishes everywhere. -/
theorem q8_entire_zero_of_ae_real (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h : ∀ᵐ a : ℝ, f a = 0) : ∀ z, f z = 0 := by
  have hc : Continuous (fun a : ℝ => f a) := hf.continuous.comp Complex.continuous_ofReal
  have hE := (hc.ae_eq_iff_eq volume continuous_const).1 h
  have hreal : ∀ a : ℝ, f a = 0 := fun a => congrFun hE a
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hne : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ≠ 0 := by
      intro k
      have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact one_div_ne_zero this
    have ht : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun k => hne k⟩
    refine ht.frequently (Frequently.of_forall fun k => ?_)
    have hk : (1 : ℂ) / ((k : ℂ) + 1) = (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by first | (push_cast; done) | (push_cast; ring) | simp
    rw [hk]
    exact hreal _
  have hEq := (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ 0) hfreq
  exact fun z => hEq (Set.mem_univ z)

/-- Fubini glue: a.e. vanishing on `S × ℝ` of entire slices gives, for a.e. `s`, vanishing everywhere. -/
theorem q8_entire_zero_ae_param {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (G : ℂ → S → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (h : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), G (p.2 : ℂ) p.1 = 0) :
    ∀ᵐ s ∂μ, ∀ z, G z s = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs
  exact q8_entire_zero_of_ae_real (fun z => G z s) (hG s) hs

end Q8S4p


/-! ## Q9: candidate R2.H2.R1 as plain theorems (a standalone reduction file of `R2.H2` is
rejected by the lint only because "R2.H2" is not a known target).
`hx` = H2extra (measurability in space + locally uniform temperate growth of `continuation`),
`hs` = the analytic step. Conclusion: this file's `H2`. -/
section Q9
/-- Camp 2.5 (first form): `H2` follows from a pointwise growth hypothesis `hx` on the continuation
and the analytic step `hs`. -/
theorem q9_R1_main
    (hx : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
    ∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hs : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
      (∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
      ∀ m : ℝ, 0 < m →
    (∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
        Continuous f → HasCompactSupport f →
        tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
        Continuous h → HasCompactSupport h →
        tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
        ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
          ‖(∫ x : Points n, ∫ y : Points k,
              T.correlation (some T.selected) (Fin.append a b)
                (WithLp.toLp 2 (Fin.append x.ofLp
                  (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
            (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
            (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
            K * Real.exp (-m * r)) →
      ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0) :
    H2 := by
  intro g C order T hP m hm hcl
  exact hs g C order T hP (hx g C order T hP) m hm hcl

/-- Non-vacuity at n = 0: H2extra's clause holds for every hierarchy. -/
theorem q9_growth_n0 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 0 → T.Tag) :
    (∀ z : Fin 0 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s)) ∧
    ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 0 → ℂ, (∀ i, ‖z i‖ ≤ R) →
      (∀ i j : Fin 0, i < j → δ ≤ (z j).im - (z i).im) →
      ∀ s : (Fin 0 → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N) := by
  refine ⟨fun z _ => ?_, ?_⟩
  · first
    | exact Subsingleton.measurable
    | exact measurable_of_countable _
  · intro R
    refine ⟨‖T.continuation v Fin.elim0 Fin.elim0‖, 0, ?_⟩
    intro δ _ _ z _ _ s _
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    have hs : s = Fin.elim0 := Subsingleton.elim _ _
    subst hz; subst hs
    first
    | simp
    | (rw [neg_zero, Real.rpow_zero, mul_one])
end Q9


/-! ## Q41: Euclidean (`root`) uniqueness of `continuation` at n = 1.
Plain theorem (not a hypothesis): the selected Euclidean 1-point correlation determines
`continuation` on all of `orderedTube 1 = ℂ`, via the identity theorem on the imaginary axis. -/
section Q41

/-- An entire function vanishing on the imaginary axis vanishes identically. -/
theorem q41_imag_zero (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (hz : ∀ t : ℝ, h ((t : ℂ) * Complex.I) = 0) : ∀ z, h z = 0 := by
  have hk : Differentiable ℂ (fun w : ℂ => h (w * Complex.I)) :=
    hh.comp (differentiable_id.mul_const _)
  have h0 := q8_entire_zero_of_ae_real (fun w => h (w * Complex.I)) hk (Filter.Eventually.of_forall hz)
  intro z
  have e : z = -z * Complex.I * Complex.I := by linear_combination z * Complex.I_sq
  have h1 : h (-z * Complex.I * Complex.I) = 0 := h0 (-z * Complex.I)
  rwa [← e] at h1

/-- n = 1: equal selected Euclidean 1-point correlations force equal continuations everywhere. -/
theorem q41_n1_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hE : ∀ x : Points 1, T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x) :
    (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s)) =
      (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s)) := by
  obtain ⟨Φ, -, hΦ⟩ := q7_points1_equiv
  funext z s
  show T.continuation v (fun _ => z) (fun _ => s) = T'.continuation v' (fun _ => z) (fun _ => s)
  have key : ∀ t : ℝ, T.continuation v (fun _ => (t : ℂ) * Complex.I) (fun _ => s) =
      T'.continuation v' (fun _ => (t : ℂ) * Complex.I) (fun _ => s) := by
    intro t
    obtain ⟨x, hx2⟩ : ∃ x : Points 1, Φ x = (t, s) := ⟨Φ.symm (t, s), Φ.apply_symm_apply _⟩
    rw [hΦ] at hx2
    have ht : time (x.ofLp 0) = t := (Prod.ext_iff.mp hx2).1
    have hs : spatial (x.ofLp 0) = s := (Prod.ext_iff.mp hx2).2
    have hI : Hierarchy.imaginaryTimes x = fun _ => (t : ℂ) * Complex.I := by
      funext i
      rw [Subsingleton.elim i 0]
      first
        | (simp only [Hierarchy.imaginaryTimes, ht])
        | (show ((time (x.ofLp 0) : ℝ) : ℂ) * Complex.I = _; rw [ht])
    have hS : Hierarchy.spatialPoints x = fun _ => s := by
      funext i
      rw [Subsingleton.elim i 0]
      first
        | (simp only [Hierarchy.spatialPoints, hs])
        | (show spatial (x.ofLp 0) = _; rw [hs])
    have r1 := hR.root v x (fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
    have r2 := hR'.root v' x (fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
    rw [hI, hS] at r1 r2
    rw [r1, r2]
    exact hE x
  have hdiff : Differentiable ℂ (fun w : ℂ => T.continuation v (fun _ => w) (fun _ => s) -
      T'.continuation v' (fun _ => w) (fun _ => s)) :=
    (q7_entire_slice T hR v s).sub (q7_entire_slice T' hR' v' s)
  have h0 := q41_imag_zero _ hdiff (fun t => sub_eq_zero.mpr (key t)) z
  exact sub_eq_zero.mp h0

/-- Any n: equal selected Euclidean correlations (at time-ordered points) give equal
continuations at every Euclidean point (purely imaginary ordered times, any spatial config). -/
theorem q41_euclid_eq {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (hE : ∀ x : Points n, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (t : Fin n → ℝ) (ht : StrictMono t) (s : Fin n → Space) :
    T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let x : Points n := WithLp.toLp 2 (fun i => ψL.symm (t i, s i))
  have hts : ∀ i, time (x.ofLp i) = t i ∧ spatial (x.ofLp i) = s i := by
    intro i
    have hp := hψ (ψL.symm (t i, s i))
    rw [ψL.apply_symm_apply] at hp
    exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  have hmono : StrictMono (fun i => time (x.ofLp i)) := by
    intro i j hij
    show time (x.ofLp i) < time (x.ofLp j)
    rw [(hts i).1, (hts j).1]
    exact ht hij
  have e1 : Hierarchy.imaginaryTimes x = fun i => (t i : ℂ) * Complex.I := by
    funext i
    show ((time (x.ofLp i) : ℝ) : ℂ) * Complex.I = _
    rw [(hts i).1]
  have e2 : Hierarchy.spatialPoints x = s := by
    funext i
    show spatial (x.ofLp i) = _
    rw [(hts i).2]
  rw [← e1, ← e2, hR.root v x (by
      intro i j hij
      show time (x.ofLp i) < time (x.ofLp j)
      exact hmono hij),
    hR'.root v' x (by
      intro i j hij
      show time (x.ofLp i) < time (x.ofLp j)
      exact hmono hij)]
  exact hE x hmono

/-- n = 2: equal selected Euclidean 2-point correlations force equal continuations on the whole
ordered tube (identity theorem in shear coordinates, via `q8_tube_zero`). -/
theorem q41_n2_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hE : ∀ x : Points 2, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (s : Fin 2 → Space) :
    ∀ z ∈ Hierarchy.orderedTube 2, T.continuation v z s = T'.continuation v' z s := by
  have hH : DifferentiableOn ℂ (fun z => T.continuation v z s - T'.continuation v' z s)
      (Hierarchy.orderedTube 2) := (hR.analytic v s).sub (hR'.analytic v' s)
  have h0 := q8_tube_zero _ hH (by
    intro ζ w hζ hw hwim
    have hpt : (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) =
        fun i => (((![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) i : ℝ) : ℂ) * Complex.I := by
      funext i
      fin_cases i <;> apply Complex.ext <;> simp [hζ, hw] <;> ring
    have hm : StrictMono (![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      first
        | (simp; linarith)
        | (show ζ.im - w.im < ζ.im + w.im; linarith)
    show T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s -
      T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s = 0
    rw [hpt, sub_eq_zero]
    exact q41_euclid_eq T T' hR hR' v v' hE _ hm s)
  intro z hz
  have h01 : (z 0).im < (z 1).im := hz (show (0 : Fin 2) < 1 by decide)
  have hz' : z = fun i => (z 0 + z 1) / 2 + (![-1, 1] : Fin 2 → ℂ) i * ((z 1 - z 0) / 2) := by
    funext i
    fin_cases i
    · first
        | (simp; ring)
        | ring
        | (show z 0 = (z 0 + z 1) / 2 + (-1) * ((z 1 - z 0) / 2); ring)
    · first
        | (simp; ring)
        | ring
        | (show z 1 = (z 0 + z 1) / 2 + 1 * ((z 1 - z 0) / 2); ring)
  have hw : 0 < ((z 1 - z 0) / 2).im := by
    first
      | (simp; linarith)
      | (rw [Complex.div_ofNat_im, Complex.sub_im]; linarith)
      | (norm_num; linarith)
  have h1 := h0 ((z 0 + z 1) / 2) ((z 1 - z 0) / 2) hw
  rw [← hz'] at h1
  exact sub_eq_zero.mp h1

end Q41

/-! ### Q42: Euclidean uniqueness of `continuation` for EVERY n.
Induction over coordinates: free coordinate k while the later ones stay purely imaginary; in the
freed variable use the 1-D identity theorem on the connected component (inside the open slice of
the tube) of the horizontal line through the point. No several-variable identity theorem needed. -/
section Q42
open Filter Topology

/-- `orderedTube n` is open. -/
theorem q42_tube_open (n : ℕ) : IsOpen (Hierarchy.orderedTube n) := by
  have he : Hierarchy.orderedTube n =
      ⋂ i : Fin n, ⋂ j : Fin n, {z : Fin n → ℂ | i < j → (z i).im < (z j).im} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_implies, forall_const]
    exact isOpen_lt (Complex.continuous_im.comp (continuous_apply i))
      (Complex.continuous_im.comp (continuous_apply j))
  · first
      | (simp only [hij, false_implies, Set.setOf_true]; exact isOpen_univ)
      | (simp [hij])

/-- Changing one coordinate is holomorphic in that coordinate. -/
theorem q42_update_differentiable {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (fun w : ℂ => Function.update z k w) := by
  refine differentiable_pi.2 fun i => ?_
  by_cases h : i = k
  · subst h
    first
      | (simp only [Function.update_self]; exact differentiable_id)
      | (simp only [Function.update_same]; exact differentiable_id)
      | (simp; exact differentiable_id')
      | fun_prop
  · simp only [Function.update_of_ne h]
    exact differentiable_const (z i)

/-- Changing one coordinate without changing its imaginary part keeps all imaginary parts. -/
theorem q42_update_im {n : ℕ} (z : Fin n → ℂ) (k : Fin n) (w : ℂ) (hw : w.im = (z k).im) (i : Fin n) :
    (Function.update z k w i).im = (z i).im := by
  by_cases h : i = k
  · subst h
    first
      | (simp only [Function.update_self]; exact hw)
      | (simp only [Function.update_same]; exact hw)
      | simpa using hw
  · simp only [Function.update_of_ne h]

/-- A function holomorphic on `orderedTube n` vanishing at all Euclidean (purely imaginary,
time-ordered) points vanishes on the whole tube. -/
theorem q42_tube_zero {n : ℕ} (H : (Fin n → ℂ) → ℂ)
    (hH : DifferentiableOn ℂ H (Hierarchy.orderedTube n))
    (h0 : ∀ t : Fin n → ℝ, StrictMono t → H (fun i => (t i : ℂ) * Complex.I) = 0) :
    ∀ z ∈ Hierarchy.orderedTube n, H z = 0 := by
  have key : ∀ k : ℕ, ∀ z ∈ Hierarchy.orderedTube n,
      (∀ i : Fin n, k ≤ i.val → (z i).re = 0) → H z = 0 := by
    intro k
    induction k with
    | zero =>
      intro z hz hre
      have hzE : z = fun i => (((z i).im : ℝ) : ℂ) * Complex.I := by
        funext i
        apply Complex.ext <;> simp [hre i (Nat.zero_le _)]
      rw [hzE]
      exact h0 (fun i => (z i).im) hz
    | succ k ih =>
      intro z hz hre
      by_cases hk : k < n
      · let kk : Fin n := ⟨k, hk⟩
        let S : Set ℂ := (fun w : ℂ => Function.update z kk w) ⁻¹' Hierarchy.orderedTube n
        have hSopen : IsOpen S :=
          (q42_tube_open n).preimage (q42_update_differentiable z kk).continuous
        have hline : ∀ w : ℂ, w.im = (z kk).im → w ∈ S := by
          intro w hw
          show StrictMono (fun i => (Function.update z kk w i).im)
          intro i j hij
          show (Function.update z kk w i).im < (Function.update z kk w j).im
          rw [q42_update_im z kk w hw i, q42_update_im z kk w hw j]
          exact hz hij
        let c : ℂ := (((z kk).im : ℝ) : ℂ) * Complex.I
        have hcim : c.im = (z kk).im := by simp [c]
        have hcre : c.re = 0 := by simp [c]
        let L : Set ℂ := (fun t : ℝ => (t : ℂ) + c) '' Set.univ
        have hLpre : IsPreconnected L :=
          isPreconnected_univ.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
        have hLS : L ⊆ S := by
          rintro _ ⟨t, -, rfl⟩
          exact hline _ (by simp [hcim])
        have hcL : c ∈ L := ⟨0, Set.mem_univ _, by simp⟩
        have hzL : z kk ∈ L := ⟨(z kk).re, Set.mem_univ _, by
          apply Complex.ext <;> simp [c]⟩
        let U : Set ℂ := connectedComponentIn S c
        have hUopen : IsOpen U := hSopen.connectedComponentIn
        have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
        have hcU : c ∈ U := mem_connectedComponentIn (hLS hcL)
        have hzU : z kk ∈ U := hLpre.subset_connectedComponentIn hcL hLS hzL
        have hUS : U ⊆ S := connectedComponentIn_subset S c
        have hdS : DifferentiableOn ℂ (fun w : ℂ => H (Function.update z kk w)) S :=
          hH.comp (q42_update_differentiable z kk).differentiableOn (fun w hw => hw)
        have hd : DifferentiableOn ℂ (fun w : ℂ => H (Function.update z kk w)) U := hdS.mono hUS
        have hfreqRe : ∃ᶠ w in 𝓝[≠] c, ((w.re : ℝ) : ℂ) = 0 :=
          q8_freq_vertical (fun w => ((w.re : ℝ) : ℂ)) c (fun ρ _ _ => by simp [hcre])
        have hevS : ∀ᶠ w in 𝓝[≠] c, w ∈ S :=
          eventually_nhdsWithin_of_eventually_nhds (hSopen.mem_nhds (hLS hcL))
        have hfreq : ∃ᶠ w in 𝓝[≠] c, (fun w : ℂ => H (Function.update z kk w)) w = 0 := by
          refine (hfreqRe.and_eventually hevS).mono ?_
          rintro w ⟨hw0, hwS⟩
          have hwre : w.re = 0 := by exact_mod_cast hw0
          refine ih _ hwS ?_
          intro i hi
          by_cases h : i = kk
          · rw [h]
            first
              | (simp only [Function.update_self]; exact hwre)
              | (simp only [Function.update_same]; exact hwre)
              | simpa using hwre
          · rw [Function.update_of_ne h]
            refine hre i ?_
            have hne : i.val ≠ k := fun he => h (Fin.ext he)
            omega
        have hEq := (hd.analyticOnNhd hUopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
          hUpre hcU hfreq
        have h1 := hEq hzU
        first
          | (simp only [Function.update_eq_self, Pi.zero_apply] at h1; exact h1)
          | simpa using h1
      · refine ih z hz fun i hi => hre i ?_
        exact absurd (lt_of_le_of_lt hi i.isLt) hk
  intro z hz
  exact key n z hz fun i hi => absurd i.isLt (not_lt.2 hi)

/-- Every n: equal selected Euclidean n-point correlations (at time-ordered points) force equal
continuations on the whole ordered tube, for every spatial configuration. -/
theorem q42_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (hE : ∀ x : Points n, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (s : Fin n → Space) :
    ∀ z ∈ Hierarchy.orderedTube n, T.continuation v z s = T'.continuation v' z s := by
  have hH : DifferentiableOn ℂ (fun z => T.continuation v z s - T'.continuation v' z s)
      (Hierarchy.orderedTube n) := (hR.analytic v s).sub (hR'.analytic v' s)
  intro z hz
  have h := q42_tube_zero _ hH (fun t ht => by
    show T.continuation v (fun i => (t i : ℂ) * Complex.I) s -
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s = 0
    rw [sub_eq_zero]
    exact q41_euclid_eq T T' hR hR' v v' hE t ht s) z hz
  exact sub_eq_zero.mp h

end Q42


/-! ## Q9b: revised candidate R2.H2.R1-v2 as plain theorems (camp 2.5).
(A) = WEAKER growth hypothesis than Q9's: measurability in space on the tube (as in Q9, restricted to the tube) plus a
locally uniform LOCAL-L1-in-space bound, polynomial in the inverse imaginary separation δ (Q9 asked a pointwise bound).
`q9b_pointwise_imp_L1` proves Q9's clause ⇒ (A), so (A) is implied by Q9's H2extra.
(B) = the analytic step "(A) ⇒ this file's H2". Conclusion of `q9b_R1v2_main`: this file's `H2`. -/
section Q9b
open MeasureTheory

/-- Camp 2.5 (R2.H2.R1-v2): `H2` follows from (A), measurability in space on the tube plus a
locally uniform local-L¹ bound `K · δ^(-N)` on the continuation, and (B), the analytic step.
(A) is OPEN. -/
theorem q9b_R1v2_main
    (hA : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
    ∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hB : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
      (∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
      ∀ m : ℝ, 0 < m →
    (∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
        Continuous f → HasCompactSupport f →
        tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
        Continuous h → HasCompactSupport h →
        tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
        ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
          ‖(∫ x : Points n, ∫ y : Points k,
              T.correlation (some T.selected) (Fin.append a b)
                (WithLp.toLp 2 (Fin.append x.ofLp
                  (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
            (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
            (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
            K * Real.exp (-m * r)) →
      ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0) :
    H2 := by
  intro g C order T hP m hm hcl
  exact hB g C order T hP (hA g C order T hP) m hm hcl

/-- (A) is WEAKER than Q9's pointwise clause (same T, n, v). -/
theorem q9b_pointwise_imp_L1 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (n : ℕ) (v : Fin n → T.Tag) :
    (          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
    (          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) := by
  rintro ⟨hmeas, hb⟩
  refine ⟨hmeas, fun R => ?_⟩
  obtain ⟨K, N, hK⟩ := hb R
  have hBm : MeasurableSet {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} := by
    have hc : IsClosed {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    exact hc.measurableSet
  have hBf : volume {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (s := {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R})
      (t := Metric.closedBall (0 : Fin n → YangMills.Space) |R|) ?_) measure_closedBall_lt_top
    intro s hs
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i => (hs i).trans (le_abs_self R)
  refine ⟨max K 0 * volume.real {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, N, ?_⟩
  intro δ hδ hδ1 z hz hsep
  have hmono : StrictMono (fun i => (z i).im) := fun i j hij => by
    have := hsep i j hij
    show (z i).im < (z j).im
    linarith
  have hbd : ∀ s ∈ {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R},
      ‖T.continuation v z s‖ ≤ max K 0 * δ ^ (-N) := fun s hs =>
    (hK δ hδ hδ1 z hz hsep s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _))
  have hint : IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s)
      {s | ∀ i, ‖s i‖ ≤ R} :=
    Measure.integrableOn_of_bounded hBf.ne (hmeas z hmono).aestronglyMeasurable
      (ae_restrict_of_forall_mem hBm hbd)
  refine ⟨hint, ?_⟩
  have hconst : IntegrableOn (fun _ : (Fin n → YangMills.Space) => max K 0 * δ ^ (-N))
      {s | ∀ i, ‖s i‖ ≤ R} := integrableOn_const hBf.ne
  refine (setIntegral_mono_on hint.norm hconst hBm hbd).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul]
  ring

/-- Non-vacuity at n = 0: (A) holds for every hierarchy (from Q9's `q9_growth_n0`). -/
theorem q9b_A_n0 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 0 → T.Tag) :
    (          (∀ z : Fin 0 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 0 → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin 0, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin 0 → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) :=
  q9b_pointwise_imp_L1 T 0 v (q9_growth_n0 T v)
end Q9b


/-! ## B2: bounded spectral projections.
Axioms of `EnergyMomentumMeasure` used: `intersection` (with left = right, gives idempotence),
`selfAdjoint`, and for the diagonal form `diagonalIdentity`. All three are stated only for
MEASURABLE sets, so the norm bound is proved for measurable sets; `b2_nonmeasurable_free` shows
that the axioms put NO constraint on `projection s` for non-measurable `s`. -/
section B2

/-- Spectral projections of measurable sets are idempotent. -/
theorem b2_projection_idem {H : HilbertSpace} (E : EnergyMomentumMeasure H) {s : Set Spacetime}
    (hs : MeasurableSet s) : (E.projection s).comp (E.projection s) = E.projection s := by
  rw [E.intersection hs hs, Set.inter_self]

/-- `‖P x‖² = Re ⟪x, P x⟫` for the spectral projection `P` of a measurable set. -/
theorem b2_norm_projection_apply_sq {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) (x : H.carrier) :
    ‖E.projection s x‖ ^ 2 = RCLike.re (inner ℂ x (E.projection s x)) := by
  have h1 : inner ℂ (E.projection s x) (E.projection s x) = inner ℂ x (E.projection s x) := by
    calc inner ℂ (E.projection s x) (E.projection s x)
        = inner ℂ ((E.projection s).adjoint x) (E.projection s x) := by rw [E.selfAdjoint hs]
      _ = inner ℂ x (E.projection s (E.projection s x)) :=
          ContinuousLinearMap.adjoint_inner_left (E.projection s) (E.projection s x) x
      _ = inner ℂ x (E.projection s x) := by
          rw [← ContinuousLinearMap.comp_apply, b2_projection_idem E hs]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h1]

/-- B2: every spectral projection of a measurable set is a contraction. -/
theorem b2_norm_projection_le_one {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) : ‖E.projection s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have h := b2_norm_projection_apply_sq E hs x
  have h2 := re_inner_le_norm (𝕜 := ℂ) x (E.projection s x)
  have h3 := norm_nonneg (E.projection s x)
  have h4 := norm_nonneg x
  rw [one_mul]
  nlinarith

/-- B2, diagonal form: ‖P(s) x‖² = μ_x(s). -/
theorem b2_norm_sq_eq_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) (x : H.carrier) :
    ‖E.projection s x‖ ^ 2 = (E.diagonal x).real s := by
  rw [b2_norm_projection_apply_sq E hs x, ← E.diagonalIdentity hs x]
  exact Complex.ofReal_re _

open Classical in
/-- B2 finding: the axioms do not constrain `projection` on non-measurable sets. Any
`EnergyMomentumMeasure` can be changed to an arbitrary operator `c` there (e.g. `2 • id`),
keeping all axioms and the same `diagonal`. So `‖projection s‖ ≤ 1` for ALL `s` is not derivable. -/
theorem b2_nonmeasurable_free {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : H.Operator) :
    ∃ E' : EnergyMomentumMeasure H,
      (∀ s, MeasurableSet s → E'.projection s = E.projection s) ∧
      (∀ s, ¬ MeasurableSet s → E'.projection s = c) ∧ E'.diagonal = E.diagonal := by
  refine ⟨{ projection := fun s => if MeasurableSet s then E.projection s else c
            empty := by simpa only [MeasurableSet.empty, ↓reduceIte] using E.empty
            univ := by simpa only [MeasurableSet.univ, ↓reduceIte] using E.univ
            intersection := fun hl hr => by
              simpa only [hl, hr, hl.inter hr, ↓reduceIte] using E.intersection hl hr
            selfAdjoint := fun hr => by simpa only [hr, ↓reduceIte] using E.selfAdjoint hr
            countablyAdditive := fun regions hm hd x => by
              simpa only [hm, MeasurableSet.iUnion hm, ↓reduceIte] using
                E.countablyAdditive regions hm hd x
            diagonal := E.diagonal
            finite := E.finite
            diagonalIdentity := fun hr x => by
              simpa only [hr, ↓reduceIte] using E.diagonalIdentity hr x }, ?_, ?_, rfl⟩
  · intro s hs
    exact if_pos hs
  · intro s hs
    exact if_neg hs

end B2

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
