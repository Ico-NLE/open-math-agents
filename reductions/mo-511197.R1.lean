import OMAStatements.S_mo_511197

-- Credit: @Ico-NLE
-- Trivial zero fibers and regular zeros are handled in the proof.
-- H1 is the three-dimensional theorem of Arutyunov and Zhukovskiy
-- (Sbornik: Mathematics 207 (2016), Section 5).
-- H2 and H3 split the remaining singular cases by the rank on the zero fiber.

/-! Sufficient conditions for bounded selections of homogeneous quadratic maps. -/

open Set Metric Filter
open scoped Topology InnerProductSpace

namespace OMA.R_mo_511197_R1

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem selection_of_sqrt_bound (Q : E → F)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ∃ x : E, Q x = y ∧ ‖x‖ ≤ C * Real.sqrt ‖y‖) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  classical
  obtain ⟨C, hC, h⟩ := h
  choose s hs hs_bound using h
  refine ⟨s, hs, ?_⟩
  intro B hB
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
  refine isBounded_iff_forall_norm_le.mpr ⟨C * Real.sqrt R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hs_bound y).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hR y hy)) hC)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem sqrt_bound_of_ball (Q : QuadraticMap ℝ E F) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R)
    (h : ball (0 : F) ε ⊆ Q '' closedBall (0 : E) R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ∃ x : E, Q x = y ∧ ‖x‖ ≤ C * Real.sqrt ‖y‖ := by
  refine ⟨Real.sqrt (2 / ε) * R, by positivity, ?_⟩
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, Q.map_zero, by simp⟩
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let a : ℝ := ε / (2 * ‖y‖)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a • y ∈ ball (0 : F) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have heq : a * ‖y‖ = ε / 2 := by dsimp [a]; field_simp
    rw [heq]
    linarith
  obtain ⟨x, hx, hxy⟩ := h hab
  have hax : Real.sqrt a⁻¹ * Real.sqrt a⁻¹ = a⁻¹ := Real.mul_self_sqrt (by positivity)
  refine ⟨Real.sqrt a⁻¹ • x, ?_, ?_⟩
  · rw [Q.map_smul, hax, hxy, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · have hainv : a⁻¹ = (2 / ε) * ‖y‖ := by dsimp [a]; field_simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hainv,
      Real.sqrt_mul (by positivity : 0 ≤ 2 / ε)]
    calc
      Real.sqrt (2 / ε) * Real.sqrt ‖y‖ * ‖x‖ ≤
          Real.sqrt (2 / ε) * Real.sqrt ‖y‖ * R :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by positivity)
      _ = Real.sqrt (2 / ε) * R * Real.sqrt ‖y‖ := by ring

variable [FiniteDimensional ℝ E]

theorem continuous_quadratic (Q : QuadraticMap ℝ E F) : Continuous (Q : E → F) := by
  let B := (QuadraticMap.associated Q).toContinuousBilinearMap
  convert B.continuous.clm_apply continuous_id using 1
  ext x
  exact (Q.associated_eq_self_apply ℝ x).symm

theorem bound_of_trivial_zero_fiber (Q : QuadraticMap ℝ E F)
    (hQ : ∀ x, Q x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖Q x‖ := by
  by_cases h : (sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h
      (continuous_norm.comp (continuous_quadratic Q)).continuousOn
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hc : 0 < ‖Q u‖ :=
      norm_pos_iff.mpr fun hQu ↦ by
        have hu_zero := hQ u hQu
        simp [hu_zero] at hu_norm
    refine ⟨‖Q u‖, hc, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst x
      simp
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx_sphere : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm),
        inv_mul_cancel₀ hx_norm.ne']
    have hh : ‖Q u‖ ≤ ‖Q (‖x‖⁻¹ • x)‖ := hmin hx_sphere
    rw [Q.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹ * ‖x‖⁻¹)] at hh
    field_simp at hh ⊢
    exact hh
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      apply h
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm),
        inv_mul_cancel₀ hx_norm.ne']
    simp [hx]

theorem selection_of_trivial_zero_fiber (Q : QuadraticMap ℝ E F)
    (hQ : ∀ x, Q x = 0 → x = 0) (hsur : Function.Surjective Q) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  obtain ⟨c, hc, hbound⟩ := bound_of_trivial_zero_fiber Q hQ
  apply selection_of_sqrt_bound Q
  refine ⟨Real.sqrt c⁻¹, by positivity, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsur y
  refine ⟨x, rfl, ?_⟩
  rw [← Real.sqrt_mul (inv_nonneg.mpr hc.le), ← Real.sqrt_sq (norm_nonneg x)]
  apply Real.sqrt_le_sqrt
  calc
    ‖x‖ ^ 2 = c⁻¹ * (c * ‖x‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ‖Q x‖ := mul_le_mul_of_nonneg_left (hbound x) (by positivity)

variable [FiniteDimensional ℝ F]

theorem selection_of_regular_zero (Q : QuadraticMap ℝ E F) {a : E} (ha : Q a = 0)
    (hQ : Function.Surjective (QuadraticMap.associated Q a)) :
    ∃ s : F → E, (∀ y, Q (s y) = y) ∧
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (s '' B) := by
  let B := (QuadraticMap.associated Q).toContinuousBilinearMap
  let L := (B a).comp (ContinuousLinearMap.id ℝ E) + B.flip a
  have hderiv : HasStrictFDerivAt (Q : E → F) L a := by
    have hb := B.hasStrictFDerivAt (x := a)
    have hi := (ContinuousLinearMap.id ℝ E).hasStrictFDerivAt (x := a)
    convert hb.clm_apply hi using 1
    · ext x
      exact (Q.associated_eq_self_apply ℝ x).symm
    · rfl
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := hQ ((2 : ℝ)⁻¹ • y)
    refine ⟨x, ?_⟩
    change QuadraticMap.associated Q a x + QuadraticMap.associated Q x a = y
    rw [Q.associated_isSymm ℝ x a, hx, ← two_smul ℝ, smul_smul]
    norm_num
  have hopen := hderiv.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hL)
  have himg : Q '' ball a 1 ∈ 𝓝 (0 : F) := by
    rw [← ha, ← hopen]
    exact image_mem_map (ball_mem_nhds _ zero_lt_one)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp himg
  apply selection_of_sqrt_bound Q
  apply sqrt_bound_of_ball Q hε (by positivity : 0 ≤ 1 + ‖a‖)
  apply hsub.trans
  apply image_mono
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add x a
    _ ≤ 1 + ‖a‖ := by
      rw [← dist_eq_norm]
      exact add_le_add_left (le_of_lt (mem_ball.mp hx)) _

theorem selection_of_nonzero_radical
    (h3 : ∀ P : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      Function.Surjective P → ∀ x, P x = 0 → x = 0)
    (Q : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3)))
    (hsur : Function.Surjective Q) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0)
    (hzero : QuadraticMap.associated Q z = 0) :
    ∃ s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4),
      (∀ y, Q (s y) = y) ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin 3)), Bornology.IsBounded B →
        Bornology.IsBounded (s '' B) := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := ℝ ∙ z
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hdim : Module.finrank ℝ Uᗮ = 3 := Submodule.finrank_orthogonal_span_singleton hz
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] Uᗮ :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hdim])
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Uᗮ.subtype.comp e.toLinearMap
  let P := Q.comp L
  have hL : ∀ x : EuclideanSpace ℝ (Fin 4), Q (x - U.starProjection x) = Q x := by
    intro x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (U.orthogonalProjectionOnto x).property
    change t • z = U.starProjection x at ht
    have hR : ∀ v, Q (v + t • z) = Q v := by
      intro v
      let B := QuadraticMap.associated Q
      have hBz : B z = 0 := hzero
      have hvz : B v z = 0 := by
        change QuadraticMap.associated Q v z = 0
        rw [Q.associated_isSymm ℝ v z, hzero]
        rfl
      have hv : B (v + t • z) = B v := by rw [map_add, map_smul, hBz, smul_zero, add_zero]
      calc
        Q (v + t • z) = B (v + t • z) (v + t • z) :=
          (Q.associated_eq_self_apply ℝ _).symm
        _ = B v v := by rw [hv, map_add, map_smul, hvz, smul_zero, add_zero]
        _ = Q v := Q.associated_eq_self_apply ℝ _
    simpa only [ht, sub_add_cancel] using (hR (x - U.starProjection x)).symm
  have hPsur : Function.Surjective P := by
    intro y
    obtain ⟨x, rfl⟩ := hsur y
    let v : Uᗮ := ⟨x - U.starProjection x, U.sub_starProjection_mem_orthogonal x⟩
    refine ⟨e.symm v, ?_⟩
    change Q ((e (e.symm v) : Uᗮ) : EuclideanSpace ℝ (Fin 4)) = Q x
    rw [e.apply_symm_apply]
    exact hL x
  obtain ⟨s, hs, hbounded⟩ := selection_of_trivial_zero_fiber P (h3 P hPsur) hPsur
  refine ⟨L ∘ s, hs, ?_⟩
  intro B hB
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hbounded B hB)
  refine isBounded_iff_forall_norm_le.mpr ⟨‖L.toContinuousLinearMap‖ * R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change ‖L (s y)‖ ≤ _
  exact (L.toContinuousLinearMap.le_opNorm (s y)).trans
    (mul_le_mul_of_nonneg_left (hR _ (mem_image_of_mem s hy)) (norm_nonneg _))


def H1 : Prop :=
  ∀ P : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
    Function.Surjective P → ∀ x, P x = 0 → x = 0

def H2 : Prop :=
  ∀ Q : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3)),
    Function.Surjective Q →
    (∃ z ≠ 0, Q z = 0) →
    (∀ z ≠ 0, QuadraticMap.associated Q z ≠ 0) →
    (∀ z, Q z = 0 → Module.finrank ℝ (LinearMap.range (QuadraticMap.associated Q z)) ≤ 1) →
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧
      ball (0 : EuclideanSpace ℝ (Fin 3)) ε ⊆ Q '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) R

def H3 : Prop :=
  ∀ Q : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3)),
    Function.Surjective Q →
    (∀ z ≠ 0, QuadraticMap.associated Q z ≠ 0) →
    (∀ z, Q z = 0 → ¬ Function.Surjective (QuadraticMap.associated Q z)) →
    (∃ z, Q z = 0 ∧ 1 < Module.finrank ℝ (LinearMap.range (QuadraticMap.associated Q z))) →
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧
      ball (0 : EuclideanSpace ℝ (Fin 3)) ε ⊆ Q '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) R

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_511197.main := by
  classical
  intro h1 h2 h3 Q hQ
  by_cases htrivial : ∀ z, Q z = 0 → z = 0
  · exact selection_of_trivial_zero_fiber Q htrivial hQ
  by_cases hregular : ∃ z, Q z = 0 ∧ Function.Surjective (QuadraticMap.associated Q z)
  · obtain ⟨z, hz, hsur⟩ := hregular
    exact selection_of_regular_zero Q hz hsur
  by_cases hradical : ∃ z ≠ 0, QuadraticMap.associated Q z = 0
  · obtain ⟨z, hz, hzero⟩ := hradical
    exact selection_of_nonzero_radical h1 Q hQ hz hzero
  have hzero : ∃ z ≠ 0, Q z = 0 := by
    by_contra hz
    apply htrivial
    intro z hz'
    by_contra hz''
    exact hz ⟨z, hz'', hz'⟩
  have hnoradical : ∀ z ≠ 0, QuadraticMap.associated Q z ≠ 0 :=
    fun z hz hzero ↦ hradical ⟨z, hz, hzero⟩
  by_cases hsmall : ∀ z, Q z = 0 →
      Module.finrank ℝ (LinearMap.range (QuadraticMap.associated Q z)) ≤ 1
  · obtain ⟨ε, R, hε, hR, hball⟩ := h2 Q hQ hzero hnoradical hsmall
    exact selection_of_sqrt_bound Q (sqrt_bound_of_ball Q hε hR hball)
  · have hlarge : ∃ z, Q z = 0 ∧
        1 < Module.finrank ℝ (LinearMap.range (QuadraticMap.associated Q z)) := by
      by_contra hn
      apply hsmall
      intro z hz
      exact le_of_not_gt fun hgt ↦ hn ⟨z, hz, hgt⟩
    have hnoregular : ∀ z, Q z = 0 → ¬ Function.Surjective (QuadraticMap.associated Q z) :=
      fun z hz hsur ↦ hregular ⟨z, hz, hsur⟩
    obtain ⟨ε, R, hε, hR, hball⟩ := h3 Q hQ hnoradical hnoregular hlarge
    exact selection_of_sqrt_bound Q (sqrt_bound_of_ball Q hε hR hball)

end OMA.R_mo_511197_R1
