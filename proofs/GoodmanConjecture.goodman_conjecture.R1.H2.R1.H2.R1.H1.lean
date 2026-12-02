import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# The bivalent quintic case of the Goodman coefficient inequality

For a bivalent normalized quintic, a violation of the cubic bound forces a
small polynomial value on the unit circle. A disk of radius one half centered
between two interior zeros has strictly larger boundary modulus. Rouché
then forces a third preimage counted with multiplicity on the unit disk.
The remaining coefficient questions concern bivalent polynomials starting
at degree six and polynomials of valence at least three.

The circle argument principle and Rouché theorem below are adapted from
Jiyuan Tan's CausalSmith, commit a7085d88d2e4b30003db7097ca374f4718da0f01.
Copyright (c) 2026 Jiyuan Tan. All rights reserved. Released under Apache 2.0
as described in LICENSE. The excerpt combines modules and omits unused lemmas.
-/

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace GoodmanQuinticRouche

/-- For [a complex-valued function](hyp:f), [a complex center](hyp:c), and [a real radius](hyp:R), [the normalized logarithmic-derivative circle integral](goal) is the integral of the function's logarithmic derivative around the positively oriented circle with that center and radius, divided by $2\pi i$.

This quantity is the winding count obtained by integrating the logarithmic derivative of a
complex-valued function around a positively oriented circle and scaling so that one enclosed
simple zero contributes one. -/
def normalizedLogDerivCircleIntegral (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (logDeriv f) c R

open Classical in
/-- For [a complex-valued function](hyp:f), [a complex center](hyp:c), and [a real radius](hyp:R), [the zero-multiplicity count](goal) is the sum of the analytic multiplicities of all zeros of the function lying strictly inside the open disk with that center and radius, with the standard totalized finite sum used when the support is not finite.

This count adds the analytic multiplicity of every zero strictly inside a given open disk;
outside finite-support settings it uses the standard totalized finite sum. -/
def zeroMultiplicityCount (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, if z ∈ ball c R then analyticOrderNatAt f z else 0

open Classical in
/-- For [a complex-valued function](hyp:f), [a complex center](hyp:c), and [a real radius](hyp:R), [the interior-zero set](goal) consists exactly of the complex numbers that are zeros of the function and lie strictly inside the open disk with that center and radius.

This set comprises exactly the zeros of a complex-valued function that lie strictly inside a
given open disk. -/
def interiorZeros (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : Set ℂ :=
  {z | z ∈ ball c R ∧ f z = 0}

end GoodmanQuinticRouche
end

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace GoodmanQuinticRouche

/-- A complex function analytic on a neighborhood of a closed disk and nonzero on its boundary
has only finitely many zeros strictly inside that disk. -/
theorem finite_interiorZeros {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hboundary : ∀ z ∈ sphere c R, f z ≠ 0) :
    (interiorZeros f c R).Finite := by
  let w : ℂ := c + R
  have hwS : w ∈ sphere c R := by simp [w, abs_of_pos hR]
  have hwC : w ∈ closedBall c R := sphere_subset_closedBall hwS
  have hmw : meromorphicOrderAt f w ≠ ⊤ := by
    rw [(hf w hwC).meromorphicOrderAt_eq,
      (hf w hwC).analyticOrderAt_eq_zero.2 (hboundary w hwS)]
    simp
  have hfinite : ∀ z ∈ closedBall c R, meromorphicOrderAt f z ≠ ⊤ :=
    fun z hz ↦ hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall c R).isPreconnected hwC hz hmw
  apply ((MeromorphicOn.divisor f (closedBall c R)).finiteSupport
    (isCompact_closedBall c R)).subset
  intro z hz
  rcases hz with ⟨hzball, hzf⟩
  have hzC : z ∈ closedBall c R := ball_subset_closedBall hzball
  have hmzero : meromorphicOrderAt f z ≠ 0 := by
    rw [(hf z hzC).meromorphicOrderAt_eq]
    simpa using (hf z hzC).analyticOrderAt_ne_zero.2 hzf
  rw [Function.mem_support, MeromorphicOn.divisor_apply hf.meromorphicOn hzC]
  intro h
  rw [WithTop.untop₀_eq_zero] at h
  exact h.elim hmzero (hfinite z hzC)

private theorem logDeriv_factorizedRational_eq_sum {D : ℂ → ℤ}
    (hD : D.HasFiniteSupport) {x : ℂ} (hx : D x = 0) :
    logDeriv (∏ᶠ u, (· - u) ^ D u) x =
      ∑ u ∈ hD.toFinset, (D u : ℂ) * (x - u)⁻¹ := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset (s := hD.toFinset)]
  · rw [show (∏ u ∈ hD.toFinset, (· - u) ^ D u) =
        fun z ↦ ∏ u ∈ hD.toFinset, (z - u) ^ D u by
          ext z
          simp]
    rw [logDeriv_prod]
    · apply Finset.sum_congr rfl
      intro u hu
      rw [logDeriv_fun_zpow (by fun_prop)]
      simp [logDeriv_apply]
    · intro u hu
      have hux : u ≠ x := by
        intro h
        subst u
        exact (Set.Finite.mem_toFinset _).mp hu hx
      exact zpow_ne_zero _ (sub_ne_zero.mpr hux.symm)
    · intro u hu
      have hux : u ≠ x := by
        intro h
        subst u
        exact (Set.Finite.mem_toFinset _).mp hu hx
      have hp : DifferentiableAt ℂ (fun y : ℂ ↦ y ^ D u) (x - u) :=
        differentiableAt_zpow.2 (.inl (sub_ne_zero.mpr hux.symm))
      exact hp.comp x (differentiableAt_id.sub_const u)
  · simp only [Function.FactorizedRational.mulSupport]
    intro y hy
    exact (Set.Finite.mem_toFinset _).mpr hy

/-- **Argument principle for a circle.** For [a positive radius `R`](hyp:hR), if
[the function `f` is complex-analytic on a neighborhood of the closed disk of
radius `R` centered at `c`](hyp:hf) and [`f` is nonzero on the boundary
circle](hyp:hboundary), then [the normalized logarithmic-derivative integral of
`f` around that circle equals the number of zeros of `f` strictly inside the
disk, counted with analytic multiplicity](goal). -/
theorem argumentPrinciple_circle {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hboundary : ∀ z ∈ sphere c R, f z ≠ 0) :
    normalizedLogDerivCircleIntegral f c R = (zeroMultiplicityCount f c R : ℂ) := by
  classical
  let U := closedBall c R
  let D := MeromorphicOn.divisor f U
  let P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ D u
  let w : ℂ := c + R
  have hwS : w ∈ sphere c R := by simp [w, abs_of_pos hR]
  have hwU : w ∈ U := sphere_subset_closedBall hwS
  have hmw : meromorphicOrderAt f w ≠ ⊤ := by
    rw [(hf w hwU).meromorphicOrderAt_eq,
      (hf w hwU).analyticOrderAt_eq_zero.2 (hboundary w hwS)]
    simp
  have hfinite : ∀ z ∈ U, meromorphicOrderAt f z ≠ ⊤ :=
    fun z hz ↦ hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall c R).isPreconnected hwU hz hmw
  have hDfinite : D.support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall c R)
  obtain ⟨g, hg, hgne, hfg⟩ :=
    hf.meromorphicOn.extract_zeros_poles (fun z ↦ hfinite z z.property) hDfinite
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf
  have hPan : AnalyticOnNhd ℂ P U := by
    intro z hz
    exact Function.FactorizedRational.analyticAt (hDnonneg z)
  have hPgan : AnalyticOnNhd ℂ (fun z ↦ P z * g z) U := hPan.mul hg
  have hfg' : f =ᶠ[codiscreteWithin U] fun z ↦ P z * g z := by
    have h0 : f =ᶠ[codiscreteWithin U] P * g := by
      simpa [P, U, smul_eq_mul] using hfg
    exact h0
  have hcU : c ∈ U := by simp [U, hR.le]
  have hlocal : f =ᶠ[𝓝[≠] c] fun z ↦ P z * g z := by
    change {z | f z = P z * g z} ∈ codiscreteWithin U at hfg'
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE] at hfg'
    filter_upwards [hfg' c hcU,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds c hR)] with z hz hzU
    exact hz.resolve_right (by simpa [U] using hzU)
  have heq : EqOn f (fun z ↦ P z * g z) U :=
    hf.eqOn_of_preconnected_of_frequently_eq hPgan
      (convex_closedBall c R).isPreconnected hcU hlocal.frequently
  have hDz (z : ℂ) (hz : z ∈ sphere c R) : D z = 0 := by
    have hzU : z ∈ U := sphere_subset_closedBall hz
    dsimp [D]
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn hzU,
      (hf z hzU).meromorphicOrderAt_eq,
      (hf z hzU).analyticOrderAt_eq_zero.2 (hboundary z hz)]
    simp
  have hlogeq : EqOn (logDeriv f)
      (fun z ↦ (∑ u ∈ hDfinite.toFinset, (D u : ℂ) * (z - u)⁻¹) + logDeriv g z)
      (sphere c R) := by
    intro z hz
    have hzU : z ∈ U := sphere_subset_closedBall hz
    have hznb : z ∉ ball c R := by
      rw [mem_ball, mem_sphere] at *
      exact not_lt_of_ge hz.ge
    have hzcl : z ∈ closure (ball c R) := by
      rw [closure_ball c hR.ne']
      exact hzU
    have hfreq : ∃ᶠ y in 𝓝[≠] z, f y = P y * g y :=
      (mem_closure_ne_iff_frequently_within.mp (by
        rw [diff_singleton_eq_self hznb]
        exact hzcl)).mono
        fun y hy ↦ heq (by exact ball_subset_closedBall hy)
    have hnear : f =ᶠ[𝓝 z] fun y ↦ P y * g y :=
      ((hf z hzU).frequently_eq_iff_eventually_eq (hPgan z hzU)).mp hfreq
    calc
      logDeriv f z = logDeriv (fun y ↦ P y * g y) z := by
        simp only [logDeriv_apply, hnear.eq_of_nhds, hnear.deriv_eq]
      _ = logDeriv P z + logDeriv g z :=
        logDeriv_mul z (Function.FactorizedRational.ne_zero (hDz z hz))
          (hgne ⟨z, hzU⟩) (hPan z hzU).differentiableAt
          (hg z hzU).differentiableAt
      _ = _ := by rw [logDeriv_factorizedRational_eq_sum hDfinite (hDz z hz)]
  have hloggan : AnalyticOnNhd ℂ (logDeriv g) U := by
    intro z hz
    exact (hg.deriv z hz).div (hg z hz) (hgne ⟨z, hz⟩)
  have hloggzero : circleIntegral (logDeriv g) c R = 0 :=
    (hloggan.differentiableOn.diffContOnCl_ball (by simp [U])).circleIntegral_eq_zero hR.le
  have hterm (u : ℂ) (hu : u ∈ hDfinite.toFinset) :
      CircleIntegrable (fun z ↦ (D u : ℂ) * (z - u)⁻¹) c R := by
    have huD : D u ≠ 0 := by simpa using hu
    have huS : u ∉ sphere c R := by
      intro hus
      exact huD (hDz u hus)
    exact ((circleIntegrable_sub_inv_iff.mpr (.inr (by simpa [abs_of_pos hR] using huS))).const_mul _)
  have hsumInt : circleIntegral
      (fun z ↦ ∑ u ∈ hDfinite.toFinset, (D u : ℂ) * (z - u)⁻¹) c R =
      ∑ u ∈ hDfinite.toFinset, (D u : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [circleIntegral.integral_fun_sum hterm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball]
    have huSupp : u ∈ D.support := by simpa using hu
    have huU : u ∈ U := (MeromorphicOn.divisor f U).supportWithinDomain huSupp
    have huNS : u ∉ sphere c R := by
      intro hus
      exact (show D u ≠ 0 by simpa using hu) (hDz u hus)
    have huUdist : dist u c ≤ R := by simpa [U, mem_closedBall] using huU
    have hdistne : dist u c ≠ R := by
      intro h
      apply huNS
      exact h
    rw [mem_ball]
    exact lt_of_le_of_ne huUdist hdistne
  have hloggCI : CircleIntegrable (logDeriv g) c R :=
    hloggan.continuousOn.mono (sphere_subset_closedBall : sphere c R ⊆ U) |>.circleIntegrable hR.le
  have hcircle : circleIntegral (logDeriv f) c R =
      ∑ u ∈ hDfinite.toFinset, (D u : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [circleIntegral.integral_congr hR.le hlogeq,
      circleIntegral.integral_add (CircleIntegrable.fun_sum _ hterm) hloggCI,
      hsumInt, hloggzero, add_zero]
  have hsum : (∑ u ∈ hDfinite.toFinset, (D u : ℂ)) =
      (zeroMultiplicityCount f c R : ℂ) := by
    unfold zeroMultiplicityCount
    rw [finsum_eq_sum_of_support_subset
      (s := hDfinite.toFinset) (fun u ↦ if u ∈ ball c R then analyticOrderNatAt f u else 0)]
    · push_cast
      apply Finset.sum_congr rfl
      intro u hu
      have huSupp : u ∈ D.support := by simpa using hu
      have huU : u ∈ U := (MeromorphicOn.divisor f U).supportWithinDomain huSupp
      have huNS : u ∉ sphere c R := by
        intro hus
        exact (show D u ≠ 0 by simpa using hu) (hDz u hus)
      have huB : u ∈ ball c R := by
        have huUdist : dist u c ≤ R := by simpa [U, mem_closedBall] using huU
        have hdistne : dist u c ≠ R := by
          intro h
          apply huNS
          exact h
        rw [mem_ball]
        exact lt_of_le_of_ne huUdist hdistne
      simp only [huB, if_true]
      congr 1
      dsimp [D]
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn huU,
        (hf u huU).meromorphicOrderAt_eq]
      have haufinite : analyticOrderAt f u ≠ ⊤ := by
        have hm := hfinite u huU
        rw [(hf u huU).meromorphicOrderAt_eq] at hm
        simpa using hm
      rw [← Nat.cast_analyticOrderNatAt haufinite]
      simp
    · intro u hu
      rw [Function.mem_support] at hu
      by_cases huB : u ∈ ball c R
      · have huU : u ∈ U := ball_subset_closedBall huB
        have haufinite : analyticOrderAt f u ≠ ⊤ := by
          have hm := hfinite u huU
          rw [(hf u huU).meromorphicOrderAt_eq] at hm
          simpa using hm
        have hDu : D u = (analyticOrderNatAt f u : ℤ) := by
          dsimp [D]
          rw [MeromorphicOn.divisor_apply hf.meromorphicOn huU,
            (hf u huU).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt haufinite]
          simp
        have hnat : analyticOrderNatAt f u ≠ 0 := by simpa [huB] using hu
        have hDne : D u ≠ 0 := by
          rw [hDu]
          exact_mod_cast hnat
        rw [hDfinite.coe_toFinset, Function.mem_support]
        exact hDne
      · simp [huB] at hu
  rw [normalizedLogDerivCircleIntegral, hcircle, ← Finset.sum_mul, hsum]
  have hK : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    norm_num [Real.pi_ne_zero]
  rw [mul_comm (zeroMultiplicityCount f c R : ℂ), inv_mul_cancel_left₀ hK]

end GoodmanQuinticRouche
end

noncomputable section

open Metric Set
open scoped Topology

namespace GoodmanQuinticRouche

/-- For [two complex-valued functions](hyp:f,g), [a real interpolation time](hyp:t), and [a complex argument](hyp:z), [the straight-line homotopy](goal) is the value at that argument of the affine combination giving weight $1-t$ to the first function and weight $t$ to the second.

This is the straight-line interpolation between two complex-valued functions, indexed from
the first endpoint at time zero to the second endpoint at time one. -/
def straightLineHomotopy (f g : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (1 - (t : ℂ)) * f z + (t : ℂ) * g z

/-- Two analytic complex functions have equal normalized logarithmic-derivative circle integrals
when every function on their straight-line interpolation is nonzero on the boundary circle. -/
theorem normalizedLogDerivCircleIntegral_eq_of_straightLineHomotopy {f g : ℂ → ℂ}
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hboundary : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere c R,
      straightLineHomotopy f g t z ≠ 0) :
    normalizedLogDerivCircleIntegral f c R =
      normalizedLogDerivCircleIntegral g c R := by
  let J : ℝ → ℂ := fun t ↦
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in Icc 0 (2 * Real.pi), deriv (circleMap c R) θ *
        (((1 - (t : ℂ)) * deriv f (circleMap c R θ) +
            (t : ℂ) * deriv g (circleMap c R θ)) /
          straightLineHomotopy f g t (circleMap c R θ))
  have hf_circle : Continuous (fun θ : ℝ ↦ f (circleMap c R θ)) := by
    simpa only [Function.comp_def] using
      hf.continuousOn.comp_continuous (continuous_circleMap c R)
        (fun θ ↦ circleMap_mem_closedBall c hR.le θ)
  have hg_circle : Continuous (fun θ : ℝ ↦ g (circleMap c R θ)) := by
    simpa only [Function.comp_def] using
      hg.continuousOn.comp_continuous (continuous_circleMap c R)
        (fun θ ↦ circleMap_mem_closedBall c hR.le θ)
  have hdf_circle : Continuous (fun θ : ℝ ↦ deriv f (circleMap c R θ)) := by
    simpa only [Function.comp_def] using
      hf.deriv.continuousOn.comp_continuous (continuous_circleMap c R)
        (fun θ ↦ circleMap_mem_closedBall c hR.le θ)
  have hdg_circle : Continuous (fun θ : ℝ ↦ deriv g (circleMap c R θ)) := by
    simpa only [Function.comp_def] using
      hg.deriv.continuousOn.comp_continuous (continuous_circleMap c R)
        (fun θ ↦ circleMap_mem_closedBall c hR.le θ)
  have hJ_restrict : Continuous (Set.restrict (Icc (0 : ℝ) 1) J) := by
    apply Continuous.const_mul
    apply continuous_parametric_integral_of_continuous
    · have ht : Continuous
          (fun a : {t : ℝ // t ∈ Icc 0 1} × ℝ ↦ (a.1.val : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      apply Continuous.mul
      · simp only [deriv_circleMap]
        fun_prop
      · apply Continuous.div
        · exact ((continuous_const.sub ht).mul (hdf_circle.comp continuous_snd)).add
            (ht.mul (hdg_circle.comp continuous_snd))
        · have hcont : Continuous fun a : {t : ℝ // t ∈ Icc 0 1} × ℝ ↦
              (1 - (a.1.val : ℂ)) * f (circleMap c R a.2) +
                (a.1.val : ℂ) * g (circleMap c R a.2) :=
            ((continuous_const.sub ht).mul (hf_circle.comp continuous_snd)).add
              (ht.mul (hg_circle.comp continuous_snd))
          simpa only [straightLineHomotopy] using hcont
        · rintro ⟨⟨t, ht⟩, θ⟩
          exact hboundary t ht (circleMap c R θ) (circleMap_mem_sphere c hR.le θ)
    · exact isCompact_Icc
  have hJ_cont : ContinuousOn J (Icc (0 : ℝ) 1) :=
    continuousOn_iff_continuous_restrict.mpr hJ_restrict
  have hderiv (t : ℝ) (z : ℂ) (hz : z ∈ sphere c R) :
      deriv (straightLineHomotopy f g t) z =
        (1 - (t : ℂ)) * deriv f z + (t : ℂ) * deriv g z := by
    have hzf : DifferentiableAt ℂ f z :=
      (hf z (sphere_subset_closedBall hz)).differentiableAt
    have hzg : DifferentiableAt ℂ g z :=
      (hg z (sphere_subset_closedBall hz)).differentiableAt
    rw [show straightLineHomotopy f g t =
        (fun w ↦ (1 - (t : ℂ)) * f w) + (fun w ↦ (t : ℂ) * g w) by rfl]
    rw [deriv_add (hzf.const_mul _) (hzg.const_mul _),
      deriv_const_mul _ hzf, deriv_const_mul _ hzg]
  have hJ_eq (t : ℝ) :
      J t = normalizedLogDerivCircleIntegral (straightLineHomotopy f g t) c R := by
    dsimp only [J]
    rw [normalizedLogDerivCircleIntegral, circleIntegral_def_Icc]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with θ
    simp only [smul_eq_mul, logDeriv_apply]
    rw [hderiv t (circleMap c R θ) (circleMap_mem_sphere c hR.le θ)]
  have hanalytic (t : ℝ) :
      AnalyticOnNhd ℂ (straightLineHomotopy f g t) (closedBall c R) := by
    exact (analyticOnNhd_const.mul hf).add (analyticOnNhd_const.mul hg)
  have hJ_nat (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      J t = (zeroMultiplicityCount (straightLineHomotopy f g t) c R : ℂ) :=
    (hJ_eq t).trans (argumentPrinciple_circle hR (hanalytic t) (hboundary t ht))
  have hf_boundary : ∀ z ∈ sphere c R, f z ≠ 0 := by
    intro z hz
    simpa [straightLineHomotopy] using hboundary 0 (by simp) z hz
  have hg_boundary : ∀ z ∈ sphere c R, g z ≠ 0 := by
    intro z hz
    simpa [straightLineHomotopy] using hboundary 1 (by simp) z hz
  let nf := zeroMultiplicityCount f c R
  let ng := zeroMultiplicityCount g c R
  have hJ0 : J 0 = (nf : ℂ) := by
    have h := hJ_nat 0 (by simp)
    have hH : straightLineHomotopy f g 0 = f := by
      funext z
      simp [straightLineHomotopy]
    rw [hH] at h
    simpa only [nf] using h
  have hJ1 : J 1 = (ng : ℂ) := by
    have h := hJ_nat 1 (by simp)
    have hH : straightLineHomotopy f g 1 = g := by
      funext z
      simp [straightLineHomotopy]
    rw [hH] at h
    simpa only [ng] using h
  have hK_cont : ContinuousOn (fun t ↦ (J t).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hJ_cont
  have hcounts : nf = ng := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hy : (nf : ℝ) + 1 / 2 ∈ Icc ((J 0).re) ((J 1).re) := by
        rw [hJ0, hJ1]
        simp only [Complex.natCast_re]
        constructor
        · norm_num
        · have hgap : nf + 1 ≤ ng := Nat.add_one_le_iff.mpr hlt
          have hgap' : (nf + 1 : ℕ) ≤ (ng : ℝ) := by exact_mod_cast hgap
          push_cast at hgap'
          linarith
      obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
        hK_cont hy
      have hnat := congrArg Complex.re (hJ_nat t ht)
      have hreal :
          (zeroMultiplicityCount (straightLineHomotopy f g t) c R : ℝ) =
            (nf : ℝ) + 1 / 2 := by
        simpa only [Complex.natCast_re] using hnat.symm.trans heq
      have hlo : nf < zeroMultiplicityCount (straightLineHomotopy f g t) c R := by
        exact_mod_cast (show (nf : ℝ) <
          (zeroMultiplicityCount (straightLineHomotopy f g t) c R : ℝ) by linarith)
      have hhi : zeroMultiplicityCount (straightLineHomotopy f g t) c R < nf + 1 := by
        exact_mod_cast (show
          (zeroMultiplicityCount (straightLineHomotopy f g t) c R : ℝ) < (nf + 1 : ℕ) by
            push_cast
            linarith)
      omega
    · have hy : (ng : ℝ) + 1 / 2 ∈ Icc ((J 1).re) ((J 0).re) := by
        rw [hJ0, hJ1]
        simp only [Complex.natCast_re]
        constructor
        · norm_num
        · have hgap : ng + 1 ≤ nf := Nat.add_one_le_iff.mpr hgt
          have hgap' : (ng + 1 : ℕ) ≤ (nf : ℝ) := by exact_mod_cast hgap
          push_cast at hgap'
          linarith
      obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
        hK_cont hy
      have hnat := congrArg Complex.re (hJ_nat t ht)
      have hreal :
          (zeroMultiplicityCount (straightLineHomotopy f g t) c R : ℝ) =
            (ng : ℝ) + 1 / 2 := by
        simpa only [Complex.natCast_re] using hnat.symm.trans heq
      have hlo : ng < zeroMultiplicityCount (straightLineHomotopy f g t) c R := by
        exact_mod_cast (show (ng : ℝ) <
          (zeroMultiplicityCount (straightLineHomotopy f g t) c R : ℝ) by linarith)
      have hhi : zeroMultiplicityCount (straightLineHomotopy f g t) c R < ng + 1 := by
        exact_mod_cast (show
          (zeroMultiplicityCount (straightLineHomotopy f g t) c R : ℝ) < (ng + 1 : ℕ) by
            push_cast
            linarith)
      omega
  calc
    normalizedLogDerivCircleIntegral f c R = (nf : ℂ) := by
      simpa [nf] using argumentPrinciple_circle hR hf hf_boundary
    _ = (ng : ℂ) := by rw [hcounts]
    _ = normalizedLogDerivCircleIntegral g c R := by
      simpa [ng] using (argumentPrinciple_circle hR hg hg_boundary).symm

/-- Two analytic complex functions have the same multiplicity-weighted number of interior zeros
when every function on their straight-line interpolation is nonzero on the boundary circle. -/
theorem zeroMultiplicityCount_eq_of_straightLineHomotopy {f g : ℂ → ℂ}
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hboundary : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere c R,
      straightLineHomotopy f g t z ≠ 0) :
    zeroMultiplicityCount f c R = zeroMultiplicityCount g c R := by
  have hf_boundary : ∀ z ∈ sphere c R, f z ≠ 0 := by
    intro z hz
    simpa [straightLineHomotopy] using hboundary 0 (by simp) z hz
  have hg_boundary : ∀ z ∈ sphere c R, g z ≠ 0 := by
    intro z hz
    simpa [straightLineHomotopy] using hboundary 1 (by simp) z hz
  have hcast : (zeroMultiplicityCount f c R : ℂ) =
      (zeroMultiplicityCount g c R : ℂ) := by
    rw [← argumentPrinciple_circle hR hf hf_boundary,
      normalizedLogDerivCircleIntegral_eq_of_straightLineHomotopy hR hf hg hboundary,
      argumentPrinciple_circle hR hg hg_boundary]
  exact_mod_cast hcast

/-- **Rouché's theorem for a circle.** For [a positive radius `R`](hyp:hR), if
[both `f` and `g` are complex-analytic on a neighborhood of the closed disk of
radius `R` centered at `c`](hyp:hf,hg) and [on the boundary circle the
discrepancy `‖g z - f z‖` is everywhere strictly smaller than
`‖f z‖`](hyp:hrouche), then [`f` and `g` have the same multiplicity-weighted number of
zeros strictly inside the disk](goal). -/
theorem rouche_circle {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hrouche : ∀ z ∈ sphere c R, ‖g z - f z‖ < ‖f z‖) :
    zeroMultiplicityCount f c R = zeroMultiplicityCount g c R := by
  apply zeroMultiplicityCount_eq_of_straightLineHomotopy hR hf hg
  intro t ht z hz hzero
  have hzero' : f z + (t : ℂ) * (g z - f z) = 0 := by
    rw [← hzero]
    simp only [straightLineHomotopy]
    ring
  have hfeq : f z = -(t : ℂ) * (g z - f z) := by
    linear_combination hzero'
  have hnorm : ‖f z‖ = t * ‖g z - f z‖ := by
    calc
      ‖f z‖ = ‖-(t : ℂ) * (g z - f z)‖ := congrArg norm hfeq
      _ = t * ‖g z - f z‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hle : ‖f z‖ ≤ ‖g z - f z‖ := by
    rw [hnorm]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (g z - f z))
  exact (not_lt_of_ge hle) (hrouche z hz)

end GoodmanQuinticRouche
end

noncomputable section
open Classical Filter Topology Metric Set GoodmanConjecture
open GoodmanQuinticRouche

namespace GoodmanQuinticCounting
lemma bounded_fiber_finite {f : ℂ → ℂ} {p : ℕ} (hf : IsPValent f p) (w : ℂ) :
    {z ∈ ball (0 : ℂ) 1 | f z = w}.Finite :=
  encard_lt_top_iff.mp ((hf.atMost w).trans_lt (by simp))

lemma exists_regular_point {f : ℂ → ℂ} {p : ℕ} (hf : IsPValent f p) :
    ∃ t ∈ ball (0 : ℂ) 1, deriv f t ≠ 0 := by
  have ha := isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf.analyticOn
  by_contra! h
  have hc (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : f z = f 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      ha.differentiableOn h hz (mem_ball_self one_pos)
  exact (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds _ one_pos)).not_finite
    ((bounded_fiber_finite hf (f 0)).subset (fun z hz => ⟨hz, hc z hz⟩))

/-- Critical points inside a compact subdisk form a finite set when the derivative is somewhere nonzero. -/
lemma critical_finite {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (someDeriv : ∃ t ∈ ball (0 : ℂ) 1, deriv f t ≠ 0) {r : ℝ} (hr : r < 1) :
    {z ∈ closedBall (0 : ℂ) r | deriv f z = 0}.Finite := by
  have hd : AnalyticOnNhd ℂ (deriv f) (ball (0 : ℂ) 1) := fun z hz => (ha z hz).deriv
  obtain ⟨t, ht, hdt⟩ := someDeriv
  have hmt : meromorphicOrderAt (deriv f) t ≠ ⊤ := by
    rw [(hd t ht).meromorphicOrderAt_eq, (hd t ht).analyticOrderAt_eq_zero.mpr hdt]
    simp
  have hsmall := hd.mono (closedBall_subset_ball hr)
  apply ((MeromorphicOn.divisor (deriv f) (closedBall (0 : ℂ) r)).finiteSupport
    (isCompact_closedBall _ _)).subset
  rintro z ⟨hz, h0⟩
  have hfin := hd.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_ball (0 : ℂ) 1).isPreconnected ht (closedBall_subset_ball hr hz) hmt
  rw [Function.mem_support, MeromorphicOn.divisor_apply hsmall.meromorphicOn hz]
  intro h
  rcases WithTop.untop₀_eq_zero.mp h with h | h
  · rw [(hsmall z hz).meromorphicOrderAt_eq] at h
    exact (hsmall z hz).analyticOrderAt_ne_zero.mpr h0 (by simpa using h)
  · exact hfin h

lemma count_as_sum {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ g (closedBall 0 R)) (hb : ∀ z ∈ sphere 0 R, g z ≠ 0) :
    zeroMultiplicityCount g 0 R =
      ∑ z ∈ (finite_interiorZeros hR ha hb).toFinset, analyticOrderNatAt g z := by
  classical
  unfold zeroMultiplicityCount
  rw [finsum_eq_sum_of_support_subset (s := (finite_interiorZeros hR ha hb).toFinset) _ ?_]
  · apply Finset.sum_congr rfl
    intro z hz
    exact if_pos (((finite_interiorZeros hR ha hb).mem_toFinset.mp hz).1)
  · intro z hz
    rw [Function.mem_support] at hz
    rw [Set.Finite.coe_toFinset]
    by_cases hz' : z ∈ ball (0 : ℂ) R
    · exact ⟨hz', apply_eq_zero_of_analyticOrderNatAt_ne_zero (by simpa [hz'] using hz)⟩
    · simp [hz'] at hz

lemma cardinal_eq_count_simple {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ g (closedBall 0 R)) (hb : ∀ z ∈ sphere 0 R, g z ≠ 0)
    (hs : ∀ z ∈ interiorZeros g 0 R, deriv g z ≠ 0) :
    (interiorZeros g 0 R).encard = (zeroMultiplicityCount g 0 R : ℕ) := by
  classical
  have hfinite := finite_interiorZeros hR ha hb
  rw [hfinite.encard_eq_coe_toFinset_card, count_as_sum hR ha hb]
  congr 1
  rw [show hfinite.toFinset.card = ∑ _z ∈ hfinite.toFinset, (1 : ℕ) by simp]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := hfinite.mem_toFinset.mp hz
  rw [analyticOrderNatAt, (ha z (ball_subset_closedBall hz'.1)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz'.2 (hs z hz')]
  rfl

lemma boundary_gap {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ g (closedBall 0 R)) (hb : ∀ z ∈ sphere 0 R, g z ≠ 0) :
    ∃ δ > 0, ∀ z ∈ sphere 0 R, δ ≤ ‖g z‖ := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hR.le) (ha.continuousOn.mono sphere_subset_closedBall).norm
  exact ⟨‖g u‖, norm_pos_iff.mpr (hb u hu), fun z hz => hmin hz⟩

/-- A nearby regular value splits every multiple zero. Rouché preserves their total count. -/
lemma realize_count {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hd : ∃ t ∈ ball (0 : ℂ) 1, deriv f t ≠ 0) (w : ℂ) {R : ℝ}
    (hR : 0 < R) (hR1 : R < 1) (hb : ∀ z ∈ sphere 0 R, f z ≠ w) :
    ∃ u : ℂ, {z ∈ ball (0 : ℂ) R | f z = u}.encard = (zeroMultiplicityCount (fun z => f z - w) 0 R : ℕ) := by
  have ha := hf.mono (closedBall_subset_ball hR1)
  have haw := ha.sub (analyticOnNhd_const (v := w))
  have hbw : ∀ z ∈ sphere 0 R, f z - w ≠ 0 := fun z hz => sub_ne_zero.mpr (hb z hz)
  obtain ⟨δ, hδ, hgap⟩ := boundary_gap hR haw hbw
  obtain ⟨u, hu, hreg⟩ := (infinite_of_mem_nhds w (ball_mem_nhds w hδ)).exists_notMem_finite
    ((critical_finite hf hd hR1).image f)
  have hdist : ‖u - w‖ < δ := by simpa [mem_ball, dist_eq_norm] using hu
  have hb' (z : ℂ) (hz : z ∈ sphere 0 R) : f z - u ≠ 0 := by
    intro he
    have := hgap z hz
    change δ ≤ ‖f z - w‖ at this
    rw [sub_eq_zero.mp he] at this
    exact hdist.not_ge this
  have hau := ha.sub (analyticOnNhd_const (v := u))
  have hcount := rouche_circle hR haw hau (fun z hz => by
    change ‖(f z - u) - (f z - w)‖ < ‖f z - w‖
    rw [show (f z - u) - (f z - w) = w - u by ring, norm_sub_rev]
    exact hdist.trans_le (hgap z hz))
  have heq := cardinal_eq_count_simple hR hau hb' (fun z hz => by
    change deriv (fun z => f z - u) z ≠ 0
    rw [deriv_sub_const]
    intro h0
    exact hreg ⟨z, ⟨ball_subset_closedBall hz.1, h0⟩, sub_eq_zero.mp hz.2⟩)
  refine ⟨u, ?_⟩
  change _ = (↑(zeroMultiplicityCount (f - fun _ => w) 0 R) : ℕ∞)
  rw [hcount]
  simpa only [interiorZeros, Pi.sub_apply, sub_eq_zero] using heq

lemma fiber_count_le {f : ℂ → ℂ} {p : ℕ} (hf : IsPValent f p) (w : ℂ) {R : ℝ}
    (hR : 0 < R) (hR1 : R < 1) (hb : ∀ z ∈ sphere 0 R, f z ≠ w) :
    zeroMultiplicityCount (fun z => f z - w) 0 R ≤ p := by
  have ⟨u, hu⟩ := realize_count (isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf.analyticOn)
    (exists_regular_point hf) w hR hR1 hb
  have hsub : {z ∈ ball (0 : ℂ) R | f z = u} ⊆ {z ∈ ball 0 1 | f z = u} :=
    fun z hz => ⟨ball_subset_ball hR1.le hz.1, hz.2⟩
  have hc := (encard_le_encard hsub).trans (hf.atMost u)
  rw [hu] at hc
  exact_mod_cast hc


end GoodmanQuinticCounting
end
noncomputable section
open Complex Metric Set

namespace GoodmanQuinticGeometry

private lemma variance (x y z : ℂ) :
    ‖x-y‖^2 + ‖x-z‖^2 + ‖y-z‖^2 =
      3*(‖x‖^2+‖y‖^2+‖z‖^2)-‖x+y+z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im]
  ring

private lemma moment (x y z : ℂ) (M a : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M)
    (hbig : 5+a < ‖x*x+x*y+x*z+y*y+y*z+z*z‖) :
    10+2*a - 3*M^2 < ‖x+y+z‖^2 := by
  have hm := (norm_nonneg x).trans hx
  have hp (u : ℂ) (hu : ‖u‖ ≤ M) : ‖u^2‖ ≤ M^2 := by
    rw [norm_pow]; gcongr
  have hid : (2:ℂ)*(x*x+x*y+x*z+y*y+y*z+z*z) = (x+y+z)^2+(x^2+y^2+z^2) := by ring
  have h := norm_add_le ((x+y+z)^2) (x^2+y^2+z^2)
  rw [← hid, norm_mul, norm_pow] at h
  norm_num only [Complex.norm_ofNat] at h
  linarith [norm_add_le (x^2+y^2) (z^2), norm_add_le (x^2) (y^2), hp x hx, hp y hy, hp z hz]

private lemma shift_sq (v u : ℂ) (M : ℝ) (hv : ‖v‖ = 1) :
    M*‖v-u‖^2 = ‖(M:ℂ)*v-u‖^2+(1-M)*(M-‖u‖^2) := by
  have hvs : v.re*v.re+v.im*v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv]; norm_num
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  linear_combination (M-M^2)*hvs

/-- A large cubic coefficient forces a small value of the three-factor product
at the point of the unit circle corresponding to a largest reciprocal root. -/
theorem exterior_small (x y z : ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hy : ‖y‖ ≤ ‖x‖) (hz : ‖z‖ ≤ ‖x‖) (hx : ‖x‖ ≤ 1)
    (hbig : 5+a < ‖x*x+x*y+x*z+y*y+y*z+z*z‖) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖(1-x*ζ)*(1-y*ζ)*(1-z*ζ)‖ ≤ (1-a)^2/40 := by
  let M := ‖x‖
  have hM : 0 < M := by
    by_contra! h
    have h0 : M = 0 := le_antisymm h (norm_nonneg _)
    have h1 : x = 0 := norm_eq_zero.mp h0
    have h2 : y = 0 := norm_eq_zero.mp (le_antisymm (hy.trans h) (norm_nonneg _))
    have h3 : z = 0 := norm_eq_zero.mp (le_antisymm (hz.trans h) (norm_nonneg _))
    simp [h1,h2,h3] at hbig
    linarith
  let d := x / (M:ℂ)
  have hc : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hdir : ‖d‖ = 1 := by simp [d, M, hM.ne']
  have heq : (M:ℂ)*d = x := by dsimp [d]; field_simp
  have hd0 : d ≠ 0 := by intro h; simp [h] at hdir
  have prodNorm (u : ℂ) : ‖1-u*d⁻¹‖ = ‖d-u‖ := by
    rw [show 1-u*d⁻¹=(d-u)*d⁻¹ by field_simp, norm_mul, norm_inv, hdir]; simp
  have hone : ‖d-x‖ = 1-M := by
    rw [show d-x=((1-M:ℝ):ℂ)*d by push_cast; linear_combination heq, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx), hdir, mul_one]
  refine ⟨d⁻¹, by simp [hdir], ?_⟩
  simp only [norm_mul, prodNorm, hone]
  have hmoment := moment x y z M a le_rfl hy hz hbig
  have hvar := variance x y z
  have hysq : ‖y‖^2 ≤ M^2 := by gcongr
  have hzsq : ‖z‖^2 ≤ M^2 := by gcongr
  have hS : ‖x-y‖^2 + ‖x-z‖^2 ≤ 12*M^2-10-2*a := by
    change ‖x-y‖^2 + ‖x-z‖^2 + ‖y-z‖^2 = 3*(M^2+‖y‖^2+‖z‖^2)-‖x+y+z‖^2 at hvar
    linarith [sq_nonneg ‖y-z‖]
  have hshift (u : ℂ) : M*‖d-u‖^2 ≤ ‖x-u‖^2+(1-M)*M := by
    rw [shift_sq d u M hdir, heq]
    gcongr
    exact sub_le_self _ (sq_nonneg _)
  have hmid : 2*M*(‖d-y‖*‖d-z‖) ≤ 12*M^2-10-2*a+2*(1-M)*M := by
    nlinarith only [hshift y,hshift z,hS,mul_nonneg hM.le (sq_nonneg (‖d-y‖-‖d-z‖))]
  have haux : ‖d-y‖*‖d-z‖ ≤ 1-a-10*(1-M) := by
    apply le_of_mul_le_mul_left (a := 2*M) _ (by positivity)
    nlinarith only [hmid, sq_nonneg (1-M), mul_nonneg ha (sub_nonneg.mpr hx)]
  have hlast := mul_le_mul_of_nonneg_left haux (sub_nonneg.mpr hx)
  nlinarith only [hlast, sq_nonneg (20*(1-M)-(1-a))]



theorem quadratic_size (x y z b : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (ha : ‖b‖ < 1) (hbig : 5+‖b‖ < ‖x*x+x*y+x*z+y*y+y*z+z*z‖) : 2 < ‖x+y+z+b‖ := by
  let e := x+y+z
  let B := e+b
  let A := ‖B‖
  let E := ‖e‖
  let a := ‖b‖
  have hE0 : 0 ≤ E := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hA0 : 0 ≤ A := norm_nonneg _
  have hm := moment x y z 1 a hx hy hz hbig
  change 10+2*a-3*1^2 < E^2 at hm
  have hlow : E-a ≤ A := by simpa [A,B,E,a,sub_eq_add_neg] using norm_sub_norm_le e (-b)
  change 2 < A
  have ha' : a < 1 := ha
  by_contra! h
  have h' : E ≤ 2+a := by linarith
  have hsq : E^2 ≤ (2+a)^2 := by gcongr
  nlinarith only [hsq,hm,mul_nonneg (sub_nonneg.mpr ha'.le) (by linarith : 0 ≤ 3+a)]

theorem exterior_any (x y z : ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hb : 5+a < ‖x*x+x*y+x*z+y*y+y*z+z*z‖) :
    ∃ ζ : ℂ, ‖ζ‖=1 ∧ ‖(1-x*ζ)*(1-y*ζ)*(1-z*ζ)‖ ≤ (1-a)^2/40 := by
  by_cases h : ‖x‖ ≤ ‖y‖
  · by_cases h' : ‖y‖ ≤ ‖z‖
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using exterior_small z y x a ha h' (h.trans h') hz
        (by convert hb using 2; ring)
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using exterior_small y x z a ha h (le_of_not_ge h') hy
        (by convert hb using 2; ring)
  · by_cases h' : ‖x‖ ≤ ‖z‖
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using exterior_small z y x a ha ((le_of_not_ge h).trans h') h' hz
        (by convert hb using 2; ring)
    · exact exterior_small x y z a ha (le_of_not_ge h) (le_of_not_ge h') hx hb

private lemma projection (u v w b : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hB : u+v+w+b ≠ 0) :
    ‖u+v+w‖*(‖u+v+w‖-2)-‖b‖ ≤ ((u/(u+v+w+b)).re)*‖u+v+w+b‖^2 := by
  let e := u+v+w
  let B := e+b
  have hn : 0 < Complex.normSq B := Complex.normSq_pos.mpr hB
  have hdiv : (u/B).re * ‖B‖^2 = (u*star B).re := by
    rw [Complex.sq_norm, Complex.div_re]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    field_simp; ring
  have hE : (u*star e).re+(v*star e).re+(w*star e).re = ‖e‖^2 := by
    rw [← Complex.add_re, ← Complex.add_re, ← add_mul, ← add_mul, Complex.sq_norm]
    change (e*star e).re = _
    simp [Complex.mul_conj]
  have hfirst (t : ℂ) (ht : ‖t‖ ≤ 1) : (t*star e).re ≤ ‖e‖ := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_star]
    simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg e)
  have hlast : -(‖b‖) ≤ (u*star b).re := by
    have := (Complex.abs_re_le_norm (u*star b))
    rw [norm_mul, norm_star] at this
    have hh := (neg_abs_le (u*star b).re)
    nlinarith only [hh,this,mul_le_mul_of_nonneg_right hu (norm_nonneg b)]
  change ‖e‖*(‖e‖-2)-‖b‖ ≤ (u/B).re*‖B‖^2
  rw [hdiv]
  simp only [B, star_add, mul_add, Complex.add_re]
  linarith [hfirst v hv, hfirst w hw]

private lemma scalar_gap {E A a : ℝ} (hE : 21/8 < E) (hE' : E ≤ 3) (ha : 0 ≤ a)
    (ha' : a < 1) (hA : 2 < A) (hl : E-a ≤ A) (hu : A ≤ E+a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ*A^2 ≤ E*(E-2)-a ∧
      (1+A)*(1-a)^2/40 < (A/4-1/(4*A))*((1+ρ)/2)^3 := by
  have hAp : 0 < A := by linarith
  have hEq : 0 ≤ (E-21/8)*(E+21/8-2) := mul_nonneg (by linarith) (by linarith)
  by_cases ha4 : 1/4 ≤ a
  · refine ⟨0, le_rfl, by nlinarith, ?_⟩
    have hsq : (1-a)^2 ≤ (3/4:ℝ)^2 := by gcongr; linarith
    have hsmall : (1-a)^2/40 < 1/64 := by linarith
    have hfac : (1+A)/64 ≤ (A/4-1/(4*A))*((1+(0:ℝ))/2)^3 := by
      field_simp
      nlinarith [mul_nonneg (by linarith : 0 ≤ A-2) (by linarith : 0 ≤ A+1)]
    apply lt_of_lt_of_le _ hfac
    nlinarith only [mul_lt_mul_of_pos_left hsmall (by linarith : 0 < 1+A)]
  · push Not at ha4
    have hAu : A ≤ 13/4 := by linarith
    have hA2 : A^2 ≤ (13/4:ℝ)^2 := by gcongr
    have hAl : 19/8 < A := by linarith
    refine ⟨1/8, by norm_num, by nlinarith, ?_⟩
    have hsq : (1-a)^2 ≤ (1:ℝ)^2 := by gcongr; linarith
    have hfac : (1+A)/40 < (A/4-1/(4*A))*((1+(1/8:ℝ))/2)^3 := by
      field_simp
      nlinarith [mul_nonneg (by linarith : 0 ≤ A-19/8) (by linarith : 0 ≤ A+1)]
    apply lt_of_le_of_lt _ hfac
    nlinarith only [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 1+A)]

/-- On the circle of radius one half centered at minus one over twice the
quadratic coefficient, the polynomial dominates its small boundary target. -/
theorem central_large (x y z b u : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (ha : ‖b‖ < 1) (hbig : 5+‖b‖ < ‖x*x+x*y+x*z+y*y+y*z+z*z‖)
    (hcirc : ‖u+(2*(x+y+z+b))⁻¹‖ = 1/2) :
    (1+‖x+y+z+b‖)*(1-‖b‖)^2/40 <
      ‖u*(1+(x+y+z+b)*u)*(1-x*u)*(1-y*u)*(1-z*u)‖ := by
  let e := x+y+z
  let B := e+b
  let A := ‖B‖
  let E := ‖e‖
  let a := ‖b‖
  have hE0 : 0 ≤ E := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hA0 : 0 ≤ A := norm_nonneg _
  have hm := moment x y z 1 a hx hy hz hbig
  change 10+2*a-3*1^2 < E^2 at hm
  have hE : 21/8 < E := by
    by_contra! h
    have ht : E^2 ≤ (21/8:ℝ)^2 := by gcongr
    linarith
  have hEE : E ≤ 3 := by dsimp [E,e]; linarith [norm_add_le x y, norm_add_le (x+y) z]
  have hlow : E-a ≤ A := by simpa [A,B,E,a,sub_eq_add_neg] using norm_sub_norm_le e (-b)
  have hupp : A ≤ E+a := norm_add_le e b
  have hA : 2 < A := by
    have ha' : a < 1 := ha
    by_contra! h
    have h' : E ≤ 2+a := by linarith
    have hsq : E^2 ≤ (2+a)^2 := by gcongr
    nlinarith only [hsq,hm,mul_nonneg (sub_nonneg.mpr ha'.le) (by linarith : 0 ≤ 3+a)]
  obtain ⟨ρ, hρ, hproj, hgap⟩ := scalar_gap hE hEE ha0 ha hA hlow hupp
  have hBn : B ≠ 0 := norm_ne_zero_iff.mp (by change A ≠ 0; linarith)
  have hAp : 0 < A := by linarith
  let C := (2*B)⁻¹
  have hC : ‖C‖ = 1/(2*A) := by simp [C, A, one_div]
  have hU : ‖u+C‖ = 1/2 := hcirc
  have hquad : A/4-1/(4*A) ≤ ‖u*(1+B*u)‖ := by
    have hid : u*(1+B*u)=B*((u+C)^2-C^2) := by dsimp [C]; field_simp; ring
    rw [hid, norm_mul]
    have h := norm_sub_norm_le ((u+C)^2) (C^2)
    rw [norm_pow, norm_pow, hU, hC] at h
    calc _ = A*((1/2)^2-(1/(2*A))^2) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left h hA0
  have lower (v : ℂ) (hv : ‖v‖ ≤ 1) (hp : E*(E-2)-a ≤ (v/B).re*A^2) :
      (1+ρ)/2 ≤ ‖1-v*u‖ := by
    have hR : ρ ≤ (v/B).re := le_of_mul_le_mul_right (hproj.trans hp) (by positivity)
    have hreal : (1+v*C).re = 1+(v/B).re/2 := by
      rw [show v*C=(v/B)/(2:ℂ) by dsimp [C]; field_simp]
      simp [Complex.div_re]
    have hnorm := Complex.re_le_norm (1+v*C)
    rw [hreal] at hnorm
    have hsub := norm_sub_norm_le (1+v*C) (v*(u+C))
    rw [show 1+v*C-v*(u+C)=1-v*u by ring, norm_mul, hU] at hsub
    linarith
  have xlo := lower x hx (projection x y z b hy hz hx hBn)
  have ylo := lower y hy (by simpa only [e,B,E,A,a,add_comm,add_assoc,add_left_comm] using
      (projection y x z b hx hz hy (by simpa only [B,e,add_comm,add_assoc,add_left_comm] using hBn)))
  have zlo := lower z hz (by simpa only [e,B,E,A,a,add_comm,add_assoc,add_left_comm] using
      (projection z x y b hx hy hz (by simpa only [B,e,add_comm,add_assoc,add_left_comm] using hBn)))
  have hnn : 0 ≤ A/4-1/(4*A) := by
    field_simp
    nlinarith [mul_nonneg (by linarith : 0 ≤ A-1) (by linarith : 0 ≤ A+1)]
  apply hgap.trans_le
  change _ ≤ ‖u*(1+B*u)*(1-x*u)*(1-y*u)*(1-z*u)‖
  rw [norm_mul, norm_mul, norm_mul]
  rw [show (A/4-1/(4*A))*((1+ρ)/2)^3 =
      (A/4-1/(4*A))*((1+ρ)/2)*((1+ρ)/2)*((1+ρ)/2) by ring]
  gcongr

end GoodmanQuinticGeometry

end
noncomputable section
open Classical Filter Topology Metric Set Polynomial Finset GoodmanConjecture
open GoodmanQuinticRouche
open GoodmanQuinticGeometry GoodmanQuinticCounting
open OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1

namespace GoodmanQuinticProof

lemma order_polynomial (P : Polynomial ℂ) (hP : P ≠ 0) (z : ℂ) :
    analyticOrderNatAt P.eval z = P.rootMultiplicity z := by
  obtain ⟨Q, h, hnd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z
  have hn : Q.eval z ≠ 0 := fun hq => hnd (dvd_iff_isRoot.mpr hq)
  have he : P.eval = (fun t : ℂ => t-z)^(P.rootMultiplicity z) * Q.eval := by
    funext t
    conv_lhs => rw [h, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rfl
  have ha : AnalyticAt ℂ (fun t : ℂ => t-z) z := by fun_prop
  have hq : AnalyticAt ℂ Q.eval z := (AnalyticOnNhd.eval_polynomial Q) z (Set.mem_univ _)
  unfold analyticOrderNatAt
  rw [he, analyticOrderAt_mul (ha.pow _) hq, analyticOrderAt_pow ha,
    (hq.analyticOrderAt_eq_zero.mpr hn), analyticOrderAt_id_sub_const_self]
  simp

lemma polynomial_count (P : Polynomial ℂ) (hP : P ≠ 0) (c : ℂ) (r : ℝ) :
    zeroMultiplicityCount P.eval c r = (P.roots.filter (· ∈ ball c r)).card := by
  classical
  unfold zeroMultiplicityCount
  rw [finsum_eq_sum_of_support_subset (s := P.roots.toFinset) _ ?_]
  · rw [← Multiset.sum_count_eq_card (s := P.roots.toFinset) (m := P.roots.filter (· ∈ ball c r)) ?_]
    · apply Finset.sum_congr rfl
      intro z _
      rw [Multiset.count_filter, count_roots, order_polynomial P hP]
    · intro a ha
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_filter ha)
  · intro z hz
    rw [Function.mem_support] at hz
    by_cases h : z ∈ ball c r
    · have hpos : analyticOrderNatAt P.eval z ≠ 0 := by simpa [h] using hz
      have he : P.eval z = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := P.eval) hpos
      exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr he)
    · simp [h] at hz

lemma root_count_le (P : Polynomial ℂ) (hp : IsPValent P.eval 2) (w : ℂ) :
    ((P-C w).roots.filter (· ∈ ball (0:ℂ) 1)).card ≤ 2 := by
  classical
  let Q := P-C w
  by_cases hQ : Q = 0
  · change (Q.roots.filter _).card ≤ 2
    simp [hQ]
  let S := (Q.roots.toFinset.filter (· ∈ ball (0:ℂ) 1))
  have hall (z : ℂ) (hz : z ∈ S) : ‖z‖ < 1 := mem_ball_zero_iff.mp (Finset.mem_filter.mp hz).2
  have hea : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ z ∈ S, ‖z‖ < r :=
    S.eventually_all.mpr fun z hz => nhdsWithin_le_nhds (Ioi_mem_nhds (hall z hz))
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
  obtain ⟨r, hrS, hr, hr1⟩ := (hea.and (hpos.and (self_mem_nhdsWithin : Set.Iio (1:ℝ) ∈ 𝓝[<] 1))).exists
  have hboundary (z : ℂ) (hz : z ∈ sphere 0 r) : P.eval z ≠ w := by
    intro he
    have hz' : z ∈ Q.roots := (mem_roots hQ).mpr (by simp [Q, Polynomial.IsRoot, he])
    have ha := hrS z (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz', closedBall_subset_ball hr1 (sphere_subset_closedBall hz)⟩)
    exact ha.ne (by simpa [mem_sphere] using hz)
  have heq : Q.eval = fun z => P.eval z-w := by funext z; simp [Q]
  have hct := fiber_count_le hp w hr hr1 hboundary
  rw [← heq, polynomial_count Q hQ] at hct
  change (Q.roots.filter _).card ≤ 2
  rwa [show Q.roots.filter (· ∈ ball (0:ℂ) 1) = Q.roots.filter (· ∈ ball (0:ℂ) r) by
    apply Multiset.filter_congr
    intro z hz
    exact ⟨fun h => mem_ball_zero_iff.mpr (hrS z (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, h⟩)),
      fun h => ball_subset_ball (le_of_lt hr1) h⟩]

private lemma triple_inside (s : Multiset ℂ) (hc : 3 ≤ s.card) :
    ∃ x y z : ℂ, ({x, y, z} : Multiset ℂ) ≤ s := by
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hx
  simp only [Multiset.card_cons] at hc
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s'.card)
  obtain ⟨s'', rfl⟩ := Multiset.exists_cons_of_mem hy
  simp only [Multiset.card_cons] at hc
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s''.card)
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
  exact ⟨x,y,z, by simp⟩



def fac (u : ℂ) : Polynomial ℂ := 1-C u*X

lemma factored (P : Polynomial ℂ) (hd : P.natDegree = 5) (hp : IsPValent P.eval 2)
    (h0 : P.coeff 0 = 0) : ∃ x y z d : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      P = (C (P.coeff 1)*X+C d*X^2)*fac x*fac y*fac z := by
  classical
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hinside : (P.roots.filter (· ∈ ball (0:ℂ) 1)).card ≤ 2 := by simpa using root_count_le P hp 0
  let inside := fun u : ℂ => u ∈ ball (0:ℂ) 1
  let out := P.roots.filter fun z => ¬inside z
  have htotal := congrArg Multiset.card (Multiset.filter_add_not inside P.roots)
  rw [Multiset.card_add, ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd] at htotal
  obtain ⟨x,y,z,hl⟩ := triple_inside out (by change 3 ≤ (P.roots.filter (fun z => ¬inside z)).card; change (P.roots.filter inside).card ≤ 2 at hinside; omega)
  have hopen (u : ℂ) (hu : u ∈ ({x,y,z} : Multiset ℂ)) : 1 ≤ ‖u‖ :=
    le_of_not_gt fun h => (Multiset.mem_filter.mp (Multiset.mem_of_le hl hu)).2 (mem_ball_zero_iff.mpr h)
  have houtx := hopen x (by simp)
  have houty := hopen y (by simp)
  have houtz := hopen z (by simp)
  have hx : x ≠ 0 := by rintro rfl; norm_num at houtx
  have hy : y ≠ 0 := by rintro rfl; norm_num at houty
  have hz : z ≠ 0 := by rintro rfl; norm_num at houtz
  have hs : ({x,y,z} : Multiset ℂ) ≤ P.roots := hl.trans (Multiset.filter_le _ _)
  have hdvd := (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (f := fun t : ℂ => X-C t) hs)).trans P.prod_multiset_X_sub_C_dvd
  obtain ⟨S, hS⟩ := hdvd
  simp at hS
  have hS0 : S ≠ 0 := by intro h; simp [h] at hS; exact hP hS
  have hSd : S.natDegree = 2 := by
    have H := congrArg natDegree hS
    simp [natDegree_mul, hS0, X_sub_C_ne_zero, hd] at H
    omega
  let T := C (-x*y*z)*S
  have idfac (v : ℂ) (h : v ≠ 0) : X-C v = C (-v)*fac v⁻¹ := by
    dsimp [fac]
    rw [mul_sub, ← mul_assoc, ← map_mul]
    simp [h]; ring
  have hfactor : P = T*fac x⁻¹*fac y⁻¹*fac z⁻¹ := by
    conv_lhs => rw [hS, idfac x hx, idfac y hy, idfac z hz]
    dsimp [T]
    simp only [map_mul, map_neg]
    ring
  have hT : T.natDegree ≤ 2 := by
    dsimp [T]; rw [natDegree_C_mul (by exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hy) hz)]; omega
  have ht0 : T.coeff 0 = 0 := by
    have H := congrArg (fun Q : Polynomial ℂ => Q.coeff 0) hfactor
    simpa [fac, h0] using H.symm
  have hh : T = C (T.coeff 1)*X+C (T.coeff 2)*X^2 := by
    simpa [sum_range_succ,ht0] using T.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have ht1 : P.coeff 1 = T.coeff 1 := by
    have H := congrArg (fun Q : Polynomial ℂ => Q.coeff 1) hfactor
    simpa [fac, mul_coeff_one, ht0] using H
  refine ⟨x⁻¹,y⁻¹,z⁻¹,T.coeff 2,?_,?_,?_,?_⟩
  · simpa using inv_le_one_of_one_le₀ houtx
  · simpa using inv_le_one_of_one_le₀ houty
  · simpa using inv_le_one_of_one_le₀ houtz
  · simpa only [ht1] using hfactor.trans (congrArg (fun Q => Q*fac x⁻¹*fac y⁻¹*fac z⁻¹) hh)

lemma coeff_fac (T : Polynomial ℂ) (u : ℂ) (j : ℕ) :
    (T*fac u).coeff (j+1) = T.coeff (j+1)-u*T.coeff j := by
  rw [fac, mul_sub, mul_one, ← mul_assoc, coeff_sub, coeff_mul_X, coeff_mul_C]
  ring

lemma coefficients (P : Polynomial ℂ) (x y z d : ℂ)
    (h : P = (C (P.coeff 1)*X+C d*X^2)*fac x*fac y*fac z) :
    P.coeff 2 = d-P.coeff 1*(x+y+z) ∧
    P.coeff 3 = -(P.coeff 1*(x*x+x*y+x*z+y*y+y*z+z*z)+P.coeff 2*(x+y+z)) := by
  let T := C (P.coeff 1)*X+C d*X^2
  have step (u : ℂ) (Q : Polynomial ℂ) : (Q*fac u).coeff 0 = Q.coeff 0 := by simp [fac]
  have h2 := congrArg (fun Q : Polynomial ℂ => Q.coeff 2) h
  have h3 := congrArg (fun Q : Polynomial ℂ => Q.coeff 3) h
  have s1 (Q : Polynomial ℂ) (v : ℂ) : (Q*fac v).coeff 1 = Q.coeff 1-v*Q.coeff 0 := coeff_fac Q v 0
  have s2 (Q : Polynomial ℂ) (v : ℂ) : (Q*fac v).coeff 2 = Q.coeff 2-v*Q.coeff 1 := coeff_fac Q v 1
  have s3 (Q : Polynomial ℂ) (v : ℂ) : (Q*fac v).coeff 3 = Q.coeff 3-v*Q.coeff 2 := coeff_fac Q v 2
  simp only [s1,s2,s3,step,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X] at h2 h3
  norm_num at h2 h3
  constructor
  · linear_combination h2
  · linear_combination h3+(x+y+z)*h2



lemma no_third_region (P : Polynomial ℂ) (hp : IsPValent P.eval 2) (hd : P.natDegree = 5)
    (c ζ : ℂ) (R : ℝ) (hR : 0 < R) (hζ : ‖ζ‖=1) (hout : R < dist ζ c)
    (hK : ball c R ⊆ ball (0:ℂ) 1)
    (htwo : ∃ v ∈ ball c R, ∃ t ∈ ball c R, v ≠ t ∧ P.eval v=0 ∧ P.eval t=0)
    (hs : ∀ u ∈ sphere c R, ‖P.eval ζ‖ < ‖P.eval u‖) : False := by
  classical
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hcont : Continuous P.eval := P.continuous
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere c R).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hR.le) hcont.norm.continuousOn
  have hclose : ζ ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball (0:ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.mpr hζ.le
  have hn : ∀ᶠ u in 𝓝 ζ, ‖P.eval u‖ < ‖P.eval v‖ :=
    hcont.norm.continuousAt.eventually_lt_const (hs v hv)
  have he : ∀ᶠ u in 𝓝 ζ, R < dist u c :=
    (continuous_id.dist continuous_const).continuousAt.eventually_const_lt hout
  obtain ⟨u, hu, hsmall, hnot⟩ := ((mem_closure_iff_frequently.mp hclose).and_eventually (hn.and he)).exists
  let w := P.eval u
  let Q := P-C w
  have hQ : Q ≠ 0 := by have H : Q.natDegree = 5 := natDegree_sub_C.trans hd; intro h; simp [h] at H
  have ha : AnalyticOnNhd ℂ P.eval (closedBall c R) := (AnalyticOnNhd.eval_polynomial P).mono (subset_univ _)
  have hb : AnalyticOnNhd ℂ Q.eval (closedBall c R) := (AnalyticOnNhd.eval_polynomial Q).mono (subset_univ _)
  have same := rouche_circle hR ha hb (fun z hz => by
    simpa [Q,w,sub_sub_cancel_left] using hsmall.trans_le (hm hz))
  rw [polynomial_count P hP, polynomial_count Q hQ] at same
  obtain ⟨v',hvb,t,ht,hne,hv0,ht0⟩ := htwo
  let A := P.roots.filter (· ∈ ball c R)
  have HA : 1 < A.toFinset.card := Finset.one_lt_card.mpr
    ⟨v', Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hv0,hvb⟩),
     t, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr ht0,ht⟩), hne⟩
  have Ha := HA.trans_le A.toFinset_card_le
  let S := Q.roots.filter (· ∈ ball c R)
  let T := Q.roots.filter (· ∈ ball (0:ℂ) 1)
  have hsub : S ≤ T := by
    apply Multiset.le_iff_count.mpr
    intro z
    by_cases hz : z ∈ ball c R
    · simp only [S,T,Multiset.count_filter,if_pos hz,if_pos (hK hz),le_refl]
    · simp only [S,T,Multiset.count_filter,if_neg hz,Nat.zero_le]
  have huT : u ∈ T := Multiset.mem_filter.mpr ⟨(mem_roots hQ).mpr (by simp [Q,w,Polynomial.IsRoot]), hu⟩
  have huS : u ∉ S := fun hs' => hnot.not_ge (mem_ball.mp (Multiset.mem_filter.mp hs').2).le
  have hcard := Multiset.card_lt_card (lt_of_le_of_ne hsub (fun h => huS (h ▸ huT)))
  have hbnd := root_count_le P hp w
  change T.card ≤ 2 at hbnd
  change 1 < A.card at Ha
  change A.card = S.card at same
  omega



/-- The bivalent Goodman third-coefficient bound for every normalized quintic. -/
theorem quintic_cubic (P : Polynomial ℂ) (hp : IsPValent P.eval 2) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) : ‖P.coeff 3‖ ≤ 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
  by_contra! hfail
  have hweak := quintic_third P hd h0 (by exact_mod_cast hp.atMost)
  have hlo : ‖P.coeff 2‖ < ‖P.coeff 1‖ := by linarith
  have h1p := (norm_nonneg _).trans_lt hlo
  have h1 : P.coeff 1 ≠ 0 := norm_ne_zero_iff.mp h1p.ne'
  obtain ⟨x,y,z,d,hx,hy,hz,hfact⟩ := factored P hd hp h0
  obtain ⟨h2,h3⟩ := coefficients P x y z d hfact
  let b := P.coeff 2 / P.coeff 1
  let e := x+y+z
  let B := e+b
  let H := x*x+x*y+x*z+y*y+y*z+z*z
  have hbn : ‖b‖ < 1 := by rw [show ‖b‖=‖P.coeff 2‖/‖P.coeff 1‖ by simp [b], div_lt_one h1p]; exact hlo
  have hBcoef : P.coeff 1 * B = d := by
    dsimp [B,e,b]; field_simp; linear_combination h2
  have he : ‖e‖ ≤ 3 := by dsimp [e]; linarith [norm_add_le x y, norm_add_le (x+y) z]
  have hid : P.coeff 3 = -(P.coeff 1)*(H+b*e) := by
    dsimp [b,H,e]; field_simp
    linear_combination h3
  have hnorm2 : ‖P.coeff 2‖=‖P.coeff 1‖*‖b‖ := by
    dsimp [b]; rw [norm_div]; field_simp
  have hlarge : 5+4*‖b‖ < ‖H+b*e‖ := by
    rw [hid,norm_mul,norm_neg,hnorm2] at hfail
    apply lt_of_mul_lt_mul_left (a := ‖P.coeff 1‖) _ h1p.le
    linarith
  have hH : 5+‖b‖ < ‖H‖ := by
    have Ht := norm_add_le H (b*e)
    rw [norm_mul] at Ht
    linarith [mul_le_mul_of_nonneg_left he (norm_nonneg b)]
  have hbig := quadratic_size x y z b hx hy hz hbn hH
  change 2 < ‖B‖ at hbig
  have hBp : 0 < ‖B‖ := by linarith
  have hB : B ≠ 0 := norm_ne_zero_iff.mp hBp.ne'
  let c : ℂ := -(2*B)⁻¹
  have hcn : ‖c‖ < 1/2 := by
    rw [show ‖c‖ = 1/(2*‖B‖) by simp [c, one_div]]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  have hval (t : ℂ) : P.eval t = P.coeff 1 * (t*(1+B*t)*(1-x*t)*(1-y*t)*(1-z*t)) := by
    calc P.eval t = ((P.coeff 1*t+d*t^2)*(1-x*t)*(1-y*t)*(1-z*t)) := by
           conv_lhs => rw [hfact]
           simp [fac]
         _ = _ := by rw [← hBcoef]; ring
  obtain ⟨ζ,hζ,hsmall⟩ := exterior_any x y z ‖b‖ (norm_nonneg _) hx hy hz hH
  apply no_third_region P hp hd c ζ (1/2) (by norm_num) hζ
  · have hh := norm_sub_norm_le ζ c
    rw [hζ,← dist_eq_norm] at hh
    linarith
  · intro t ht
    apply mem_ball_zero_iff.mpr
    have h := mem_ball.mp ht
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le t c]
  · refine ⟨0, ?_, -B⁻¹, ?_, ?_, by simpa [coeff_zero_eq_eval_zero] using h0, ?_⟩
    · simpa [mem_ball,dist_eq_norm] using hcn
    · rw [mem_ball,dist_eq_norm,show -B⁻¹-c=c by dsimp [c]; field_simp; ring]
      exact hcn
    · simp [hB]
    · simp [hval,hB]
  · intro t ht
    have hc : ‖t+(2*(x+y+z+b))⁻¹‖ = 1/2 := by simpa [mem_sphere,dist_eq_norm,c,B,e] using ht
    have hlow := central_large x y z b t hx hy hz hbn hH hc
    let F (u : ℂ) := u*(1+B*u)*(1-x*u)*(1-y*u)*(1-z*u)
    have hζb : ‖1+B*ζ‖ ≤ 1+‖B‖ := by simpa [norm_mul,hζ] using norm_add_le (1:ℂ) (B*ζ)
    have hu : ‖F ζ‖ ≤ (1+‖B‖)*(1-‖b‖)^2/40 := by
      rw [show F ζ = (ζ*(1+B*ζ))*((1-x*ζ)*(1-y*ζ)*(1-z*ζ)) by dsimp [F]; ring]
      rw [norm_mul,norm_mul,hζ,one_mul]
      calc _ ≤ (1+‖B‖)*((1-‖b‖)^2/40) := mul_le_mul hζb hsmall (norm_nonneg _) (by positivity)
           _ = _ := by ring
    simpa only [hval,F,norm_mul,B,e] using mul_lt_mul_of_pos_left (hu.trans_lt hlow) h1p

theorem bivalent_quintic (P : Polynomial ℂ) (hp : IsPValent P.eval 2) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (n : ℕ) (hn : 2 < n) :
    ‖GoodmanConjecture.coeff P.eval n‖ ≤ goodmanBound P.eval 2 n := by
  by_cases h : n = 3
  · subst n
    have hI : Finset.Icc 1 2 = ({1,2}:Finset ℕ) := by decide
    simp only [goodmanBound, taylor_coeff_eval,hI]
    norm_num [Nat.factorial,Finset.sum_insert,Finset.sum_singleton]
    exact quintic_cubic P hp hd h0
  · exact quintic_goodman P n hd h0 (by exact_mod_cast hp.atMost) hn (Or.inl h)

end GoodmanQuinticProof

end

theorem OMA.solution : OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro P hd hzero hf
  exact GoodmanQuinticProof.quintic_cubic P hf hd hzero
