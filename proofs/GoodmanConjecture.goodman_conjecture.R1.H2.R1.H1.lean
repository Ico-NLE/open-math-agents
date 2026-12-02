import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1
import Mathlib

/-!
# Exact valence of Taylor sections on smaller disks

The circle argument principle and Rouché theorem below are adapted from
Jiyuan Tan's CausalSmith, commit a7085d88d2e4b30003db7097ca374f4718da0f01,
in the Causalean complex-analysis ArgumentPrinciple modules.
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under the Apache 2.0 license in LICENSE. The excerpt combines the
relevant modules and omits unused lemmas.

The Goodman-specific proof starts in the namespace GoodmanSections.
-/

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace Causalean.Mathlib.Analysis.Complex.ArgumentPrinciple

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

end Causalean.Mathlib.Analysis.Complex.ArgumentPrinciple
end

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace Causalean.Mathlib.Analysis.Complex.ArgumentPrinciple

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

end Causalean.Mathlib.Analysis.Complex.ArgumentPrinciple
end

noncomputable section

open Metric Set
open scoped Topology

namespace Causalean.Mathlib.Analysis.Complex.ArgumentPrinciple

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

end Causalean.Mathlib.Analysis.Complex.ArgumentPrinciple
end

noncomputable section
open Classical Filter Topology Metric Set GoodmanConjecture
open Causalean.Mathlib.Analysis.Complex.ArgumentPrinciple

namespace GoodmanSections

def sectionFn (f : ℂ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range m, coeff f j * z ^ j

lemma taylor_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : HasSum (fun j => coeff f j * z ^ j) (f z) := by
  simpa only [coeff, div_eq_mul_inv, sub_zero, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using Complex.hasSum_taylorSeries_on_ball hf hz

/-- Taylor sections converge uniformly on every closed disk strictly inside the domain. -/
lemma uniform_sections {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn (sectionFn f) f atTop (closedBall 0 r) := by
  have hr' : (r : ℂ) ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, abs_of_nonneg hr]
  have hsum := (taylor_hasSum hf hr').summable.norm
  have hbound : Summable (fun j => ‖coeff f j‖ * r ^ j) := by
    simpa [norm_mul, norm_pow, abs_of_nonneg hr] using hsum
  apply (tendstoUniformlyOn_tsum_nat (f := fun j (z : ℂ) => coeff f j * z ^ j) hbound ?_).congr_right
  · intro z hz
    exact (taylor_hasSum hf (closedBall_subset_ball hr1 hz)).tsum_eq
  · intro j z hz
    rw [norm_mul, norm_pow]
    gcongr
    exact mem_closedBall_zero_iff.mp hz

lemma bounded_fiber_finite {f : ℂ → ℂ} {p : ℕ} (hf : IsPValent f p) (w : ℂ) :
    {z ∈ ball (0 : ℂ) 1 | f z = w}.Finite :=
  encard_lt_top_iff.mp ((hf.atMost w).trans_lt (by simp))

lemma choose_circle {f : ℂ → ℂ} {p : ℕ} (hf : IsPValent f p)
    (w : ℂ) {a b : ℝ} (hab : a < b) (hb : b ≤ 1) :
    ∃ R ∈ Ioo a b, ∀ z ∈ sphere (0 : ℂ) R, f z ≠ w := by
  have hfin := (bounded_fiber_finite hf w).image (fun z : ℂ => ‖z‖)
  obtain ⟨R, hR, havoid⟩ := (Set.Ioo_infinite hab).exists_notMem_finite hfin
  refine ⟨R, hR, fun z hz he => havoid ?_⟩
  have hnorm : ‖z‖ = R := by simpa [mem_sphere] using hz
  exact ⟨z, ⟨mem_ball_zero_iff.mpr (hnorm ▸ hR.2.trans_le hb), he⟩, hnorm⟩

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

lemma cardinal_le_count {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ g (closedBall 0 R)) (hb : ∀ z ∈ sphere 0 R, g z ≠ 0) :
    (interiorZeros g 0 R).encard ≤ (zeroMultiplicityCount g 0 R : ℕ) := by
  classical
  have hfinite := finite_interiorZeros hR ha hb
  rw [hfinite.encard_eq_coe_toFinset_card, count_as_sum hR ha hb]
  apply Nat.cast_le.mpr
  rw [show hfinite.toFinset.card = ∑ _z ∈ hfinite.toFinset, (1 : ℕ) by simp]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨hzb, hgz⟩ := hfinite.mem_toFinset.mp hz
  have hzs : (R : ℂ) ∈ sphere (0 : ℂ) R := by simp [abs_of_pos hR]
  have hw := sphere_subset_closedBall hzs
  have hm : meromorphicOrderAt g (R : ℂ) ≠ ⊤ := by
    rw [(ha _ hw).meromorphicOrderAt_eq, (ha _ hw).analyticOrderAt_eq_zero.mpr (hb _ hzs)]
    simp
  have hzC := ball_subset_closedBall hzb
  have hmf := ha.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_closedBall (0 : ℂ) R).isPreconnected hw hzC hm
  rw [(ha z hzC).meromorphicOrderAt_eq] at hmf
  have hnf : analyticOrderAt g z ≠ ⊤ := by simpa using hmf
  apply Nat.pos_of_ne_zero
  intro hn
  apply (ha z hzC).analyticOrderAt_ne_zero.mpr hgz
  rw [← Nat.cast_analyticOrderNatAt hnf, hn]
  rfl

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

lemma section_analytic (f : ℂ → ℂ) (m : ℕ) {s : Set ℂ} : AnalyticOnNhd ℂ (sectionFn f m) s := by
  intro z _
  unfold sectionFn
  fun_prop

lemma sections_stable {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f (ball 0 1))
    (w : ℂ) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) (hb : ∀ z ∈ sphere 0 R, f z ≠ w) :
    ∃ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ u ∈ ball w ε,
      (∀ z ∈ sphere 0 R, sectionFn f m z ≠ u) ∧
      zeroMultiplicityCount (fun z => sectionFn f m z - u) 0 R =
        zeroMultiplicityCount (fun z => f z - w) 0 R := by
  have haw : AnalyticOnNhd ℂ (fun z => f z - w) (closedBall 0 R) :=
    (ha.mono (closedBall_subset_ball hR1)).sub analyticOnNhd_const
  obtain ⟨δ, hδ, hgap⟩ := boundary_gap hR haw (fun z hz => sub_ne_zero.mpr (hb _ hz))
  refine ⟨δ / 3, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (uniform_sections ha.differentiableOn hR.le hR1) (δ / 3) (by positivity)] with m hm
  intro u hu
  have hau : AnalyticOnNhd ℂ (fun z => sectionFn f m z - u) (closedBall 0 R) :=
    (section_analytic f m).sub analyticOnNhd_const
  have small (z : ℂ) (hz : z ∈ sphere 0 R) :
      ‖(sectionFn f m z - u) - (f z - w)‖ < ‖f z - w‖ := by
    have hc := hm z (sphere_subset_closedBall hz)
    rw [dist_comm, dist_eq_norm] at hc
    have hd : ‖w - u‖ < δ / 3 := by simpa [mem_ball, dist_comm, dist_eq_norm] using hu
    have h := hgap z hz
    change δ ≤ ‖f z - w‖ at h
    calc ‖(sectionFn f m z - u) - (f z - w)‖ =
        ‖(sectionFn f m z - f z) + (w - u)‖ := by congr 1; ring
         _ ≤ _ := norm_add_le _ _
         _ < _ := by linarith
  refine ⟨?_, (rouche_circle hR haw hau small).symm⟩
  intro z hz he
  have h := small z hz
  simp only [he, sub_self, zero_sub, norm_neg] at h
  exact lt_irrefl _ h

/-- For each target value choose a zero-free circle enclosing the smaller disk. Compactness makes the valence bound uniform over all bounded target values. -/
lemma upper_sections {f : ℂ → ℂ} {p : ℕ} (hf : IsPValent f p) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℂ, {z ∈ ball (0 : ℂ) r | sectionFn f m z = u}.encard ≤ p := by
  have ha := isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf.analyticOn
  let good := fun (q : ℕ × ℂ) => {z ∈ ball (0 : ℂ) r | sectionFn f q.1 z = q.2}.encard ≤ p
  have loc (w : ℂ) : {q | good q} ∈ (atTop : Filter ℕ) ×ˢ 𝓝 w := by
    obtain ⟨R, hR, hb⟩ := choose_circle hf w hr1 le_rfl
    obtain ⟨ε, hε, hm⟩ := sections_stable ha w (hr.trans hR.1) hR.2 hb
    apply mem_prod_iff.mpr
    refine ⟨_, hm, ball w ε, ball_mem_nhds _ hε, ?_⟩
    rintro ⟨m, u⟩ ⟨hm', hu⟩
    obtain ⟨hb', hc⟩ := hm' u hu
    have hau : AnalyticOnNhd ℂ (fun z => sectionFn f m z - u) (closedBall 0 R) :=
      (section_analytic f m).sub analyticOnNhd_const
    have hsub : {z ∈ ball (0 : ℂ) r | sectionFn f m z = u} ⊆
        interiorZeros (fun z => sectionFn f m z - u) 0 R :=
      fun z hz => ⟨ball_subset_ball hR.1.le hz.1, sub_eq_zero.mpr hz.2⟩
    apply (encard_le_encard hsub).trans
    apply (cardinal_le_count (hr.trans hR.1) hau (fun z hz => sub_ne_zero.mpr (hb' z hz))).trans
    rw [hc]
    exact_mod_cast fiber_count_le hf w (hr.trans hR.1) hR.2 hb
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (ha.continuousOn.mono (closedBall_subset_ball hr1))
  have hcompact := (isCompact_closedBall (0 : ℂ) (B + 1)).mem_prod_nhdsSet_of_forall
    (fun w _ => loc w)
  obtain ⟨T, hT, U, hU, hTU⟩ := mem_prod_iff.mp hcompact
  filter_upwards [hT, Metric.tendstoUniformlyOn_iff.mp
    (uniform_sections ha.differentiableOn hr.le hr1) 1 one_pos] with m hm hclose
  intro u
  by_cases hu : u ∈ closedBall (0 : ℂ) (B + 1)
  · exact hTU (show (m, u) ∈ T ×ˢ U from ⟨hm, subset_of_mem_nhdsSet hU hu⟩)
  · have hempty : {z ∈ ball (0 : ℂ) r | sectionFn f m z = u} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, rfl⟩
      apply hu
      apply mem_closedBall_zero_iff.mpr
      have h := hclose z (ball_subset_closedBall hz)
      rw [dist_comm, dist_eq_norm] at h
      have h' := hB z (ball_subset_closedBall hz)
      linarith [norm_sub_norm_le (sectionFn f m z) (f z)]
    rw [hempty, encard_empty]
    exact bot_le

lemma realize_positive {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hb : ∀ z ∈ sphere 0 r, g z ≠ w)
    (hp : 0 < zeroMultiplicityCount (fun z => g z - w) 0 r) :
    ∃ u : ℂ, {z ∈ ball (0 : ℂ) r | g z = u}.encard = (zeroMultiplicityCount (fun z => g z - w) 0 r : ℕ) := by
  apply realize_count ha _ w hr hr1 hb
  by_contra! h
  have ha' : AnalyticOnNhd ℂ (fun z => g z - w) (closedBall 0 r) :=
    (ha.mono (closedBall_subset_ball hr1)).sub analyticOnNhd_const
  have hb' (z : ℂ) (hz : z ∈ sphere 0 r) := sub_ne_zero.mpr (hb z hz)
  have he : interiorZeros (fun z => g z - w) 0 r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, he⟩
    have hrs : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [abs_of_pos hr]
    exact hb _ hrs ((isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected ha.differentiableOn h
      (closedBall_subset_ball hr1 (sphere_subset_closedBall hrs)) (ball_subset_ball hr1.le hz)).trans
        (sub_eq_zero.mp he))
  rw [count_as_sum hr ha' hb'] at hp
  have hfin := finite_interiorZeros hr ha' hb'
  have hempty : hfin.toFinset = ∅ := by ext z; simp [he]
  rw [hempty, Finset.sum_empty] at hp
  exact lt_irrefl _ hp

/-- A disk containing the entire extremal fiber retains its valence under sufficiently long Taylor truncations. -/
lemma exact_sections {f : ℂ → ℂ} {p : ℕ} (hf : IsPValent f p) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ᶠ m : ℕ in atTop,
      (∀ u : ℂ, {z ∈ ball (0 : ℂ) r | sectionFn f m z = u}.encard ≤ p) ∧
      ∃ u : ℂ, {z ∈ ball (0 : ℂ) r | sectionFn f m z = u}.encard = p := by
  obtain ⟨w, hw⟩ := hf.exactly
  let S := {z ∈ ball (0 : ℂ) 1 | f z = w}
  have hfin : S.Finite := bounded_fiber_finite hf w
  have hall : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ z ∈ S, ‖z‖ < r :=
    hfin.eventually_all.mpr fun z hz => nhdsWithin_le_nhds (Ioi_mem_nhds (mem_ball_zero_iff.mp hz.1))
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
  filter_upwards [hall, hpos, (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] 1)] with r hs hr hr1
  change r < 1 at hr1
  have hset : interiorZeros (fun z => f z - w) 0 r = S := by
    ext z
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨ball_subset_ball hr1.le hz, sub_eq_zero.mp he⟩
    · intro hz
      exact ⟨mem_ball_zero_iff.mpr (hs z hz), sub_eq_zero.mpr hz.2⟩
  have hb (z : ℂ) (hz : z ∈ sphere 0 r) : f z ≠ w := by
    intro he
    have hnorm : ‖z‖ = r := by simpa [mem_sphere] using hz
    exact (hs z ⟨closedBall_subset_ball hr1 (sphere_subset_closedBall hz), he⟩).ne hnorm
  have ha := isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf.analyticOn
  have ha' : AnalyticOnNhd ℂ (fun z => f z - w) (closedBall 0 r) :=
    (ha.mono (closedBall_subset_ball hr1)).sub analyticOnNhd_const
  have hc := cardinal_le_count hr ha' (fun z hz => sub_ne_zero.mpr (hb z hz))
  rw [hset, show S.encard = p from hw] at hc
  have hle : p ≤ zeroMultiplicityCount (fun z => f z - w) 0 r := by exact_mod_cast hc
  obtain ⟨ε, hε, hstable⟩ := sections_stable ha w hr hr1 hb
  filter_upwards [upper_sections hf hr hr1, hstable] with m hupper hm
  obtain ⟨hb', hcount⟩ := hm w (mem_ball_self hε)
  have hle' := hcount.ge.trans' hle
  obtain ⟨u, hu⟩ := realize_positive (section_analytic f m) w hr hr1 hb'
    ((Nat.zero_lt_of_lt hf.one_le_p).trans_le hle')
  exact ⟨hupper, u, le_antisymm (hupper u) (hu ▸ by exact_mod_cast hle')⟩

/-- Multiplication by the positive radius identifies the two fibers bijectively. -/
lemma dilation_card (g : ℂ → ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    {z ∈ ball (0 : ℂ) 1 | g ((r : ℂ) * z) = w}.encard =
      {z ∈ ball (0 : ℂ) r | g z = w}.encard := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let s := {z ∈ ball (0 : ℂ) 1 | g ((r : ℂ) * z) = w}
  have he : (fun z : ℂ => (r : ℂ) * z) '' s = {z ∈ ball (0 : ℂ) r | g z = w} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxg⟩, rfl⟩
      refine ⟨mem_ball_zero_iff.mpr ?_, hxg⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
    · rintro ⟨hz, he⟩
      have hid : (r : ℂ) * (z / (r : ℂ)) = z := by field_simp
      refine ⟨z / (r : ℂ), ⟨mem_ball_zero_iff.mpr ?_, (congrArg g hid).trans he⟩, hid⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
      exact mem_ball_zero_iff.mp hz
  rw [← he, (mul_right_injective₀ hr').encard_image]

lemma approximation :
  ∀ (f : ℂ → ℂ) (p : ℕ), 2 ≤ p → IsPValent f p → IsNormalized f →
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ N : ℕ, ∃ m ≥ N,
      let fiber := fun w : ℂ => {z ∈ ball (0 : ℂ) 1 |
        ∑ j ∈ Finset.range (m+1), coeff f j * ((r : ℂ) * z)^j = w}
      (∀ w, (fiber w).encard ≤ p) ∧ ∃ w, (fiber w).encard = p := by
  intro f p _ hf _
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
  filter_upwards [exact_sections hf, hpos] with r hex hr
  obtain ⟨M, hM⟩ := eventually_atTop.mp hex
  intro N
  let m := max M N
  obtain ⟨hu, u, he⟩ := hM (m + 1) (by dsimp [m]; omega)
  refine ⟨m, le_max_right _ _, fun w => (dilation_card (sectionFn f (m+1)) w hr).le.trans (hu w),
    u, (dilation_card (sectionFn f (m+1)) u hr).trans he⟩

end GoodmanSections

end

theorem OMA.solution : OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1.H1 :=
  GoodmanSections.approximation
