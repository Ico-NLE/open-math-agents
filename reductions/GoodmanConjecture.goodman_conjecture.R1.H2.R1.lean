import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R1

/-!
# Taylor sections and the polynomial coefficient problem

The first question asks whether arbitrarily long Taylor sections preserve
exact valence on disks with radii sufficiently close to one from below.
The second question involves only complex polynomials of degree at least three above
the valence. For bivalent quintics only the third coefficient with larger first than second
coefficient modulus remains. The penultimate coefficient of a polynomial of degree `p + 2` is bounded
using two exterior roots of a regular fiber. Dilation preserves the first coefficients up to explicit
powers of the radius. Letting the radius tend to one gives the desired bound.
-/

open GoodmanConjecture Filter Topology Polynomial Finset

namespace OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1

/-- On radii sufficiently close to one, arbitrarily long Taylor sections
have exactly the same valence as the original function. -/
def H1 : Prop :=
  ∀ (f : ℂ → ℂ) (p : ℕ), 2 ≤ p → IsPValent f p → IsNormalized f →
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ N : ℕ, ∃ m ≥ N,
      let fiber := fun w : ℂ => {z ∈ Metric.ball (0 : ℂ) 1 |
        ∑ j ∈ Finset.range (m + 1), coeff f j * ((r : ℂ) * z) ^ j = w}
      (∀ w, (fiber w).encard ≤ p) ∧ ∃ w, (fiber w).encard = p

/-- A sharp coefficient estimate for polynomials with at most `p` roots of
`P(z) = w` in the disk for every `w`. Only degrees above `p + 2` can contribute an unresolved case. -/
def H2 : Prop :=
  ∀ (P : Polynomial ℂ) (p n : ℕ), 2 ≤ p → p < n → p + 3 ≤ P.natDegree → n ≤ P.natDegree →
    (p = 2 → P.natDegree = 5 → n = 3 ∧ ‖P.coeff 2‖ < ‖P.coeff 1‖) →
    P.coeff 0 = 0 →
    (∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ p) →
    (∃ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard = p) →
    ‖P.coeff n‖ ≤ ∑ k ∈ Finset.Icc 1 p,
      (2 * k * (n + p).factorial : ℝ) /
        ((p - k).factorial * (p + k).factorial * (n - p - 1).factorial *
          ((n : ℝ) ^ 2 - k ^ 2)) * ‖P.coeff k‖

/-- If the leading coefficient dominated the sum of all the others, a small
regular value would have every preimage inside the unit disk. -/
lemma leading_le_sum (P : Polynomial ℂ) (p : ℕ) (hd : p < P.natDegree)
    (hv : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ p) :
    ‖P.coeff P.natDegree‖ ≤ ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖ := by
  classical
  by_contra! h
  let d := P.natDegree
  let S := ∑ j ∈ Finset.range d, ‖P.coeff j‖
  have hgap : 0 < ‖P.coeff d‖ - S := sub_pos.mpr h
  have hball := infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds (0 : ℂ) hgap)
  obtain ⟨w, hw, hreg⟩ := hball.exists_notMem_finset (P.derivative.roots.toFinset.image P.eval)
  have hsmall : ‖w‖ < ‖P.coeff d‖ - S := mem_ball_zero_iff.mp hw
  let Q := P - C w
  have hdeg : Q.natDegree = d := natDegree_sub_C
  have hQ : Q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hD : P.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hroots : Q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! hz
    obtain ⟨hroot, hcrit⟩ := (one_lt_rootMultiplicity_iff_isRoot hQ).mp hz
    have he : P.eval z = w := by simpa [Q, Polynomial.IsRoot, sub_eq_zero] using hroot
    have hdz : P.derivative.IsRoot z := by simpa [Q] using hcrit
    apply hreg
    exact Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hD).mpr hdz), he⟩
  have hall (z : ℂ) (hz : z ∈ Q.roots) : z ∈ Metric.ball (0 : ℂ) 1 := by
    have he : P.eval z = w := by simpa [Q, Polynomial.IsRoot, sub_eq_zero] using (mem_roots hQ).mp hz
    by_contra hz'
    have hzn : 1 ≤ ‖z‖ := le_of_not_gt (fun hl => hz' (mem_ball_zero_iff.mpr hl))
    let t := ∑ j ∈ Finset.range d, P.coeff j * z ^ j
    have hsum : t + P.coeff d * z ^ d = w := by
      simpa [t, d, eval_eq_sum_range, Finset.sum_range_succ] using he
    have hbound : ‖t‖ ≤ S * ‖z‖ ^ d := by
      calc ‖t‖ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
           _ ≤ S * ‖z‖ ^ d := by
             rw [show S = ∑ j ∈ Finset.range d, ‖P.coeff j‖ from rfl, Finset.sum_mul]
             apply Finset.sum_le_sum
             intro j hj
             rw [norm_mul, norm_pow]
             gcongr
             exact (Finset.mem_range.mp hj).le
    have hlast : ‖P.coeff d‖ * ‖z‖ ^ d ≤ ‖w‖ + ‖t‖ := by
      rw [← norm_pow, ← norm_mul, show P.coeff d * z ^ d = w - t by linear_combination hsum]
      exact norm_sub_le _ _
    have hgap' := le_mul_of_one_le_right hgap.le (one_le_pow₀ hzn (n := d))
    nlinarith only [hgap', hsmall, hlast, hbound]
  have hsub : (↑Q.roots.toFinset : Set ℂ) ⊆ {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w} := by
    intro z hz
    have hzr := Multiset.mem_toFinset.mp hz
    exact ⟨hall z hzr, by simpa [Q, Polynomial.IsRoot, sub_eq_zero] using (mem_roots hQ).mp hzr⟩
  have hc := (Set.encard_le_encard hsub).trans (hv w)
  rw [Set.encard_coe_eq_coe_finsetCard, Multiset.toFinset_card_of_nodup hroots,
    ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hdeg] at hc
  exact hd.not_ge (by exact_mod_cast hc)

/-- A regular nearby fiber has at least degree minus valence distinct exterior roots. -/
lemma exterior_roots_eventually (P : Polynomial ℂ) (p : ℕ) (hd : p < P.natDegree)
    (hv : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ p) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0, ∃ outside : Finset ℂ, P.natDegree - p ≤ outside.card ∧
      ∀ u ∈ outside, 1 ≤ ‖u‖ ∧ P.eval u = w := by
  classical
  let critical := P.derivative.roots.toFinset.image P.eval
  have avoid : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∉ critical :=
    (nhdsNE_le_cofinite 0) critical.finite_toSet.compl_mem_cofinite
  filter_upwards [avoid] with w hw
  let Q := P - C w
  have hdeg : Q.natDegree = P.natDegree := natDegree_sub_C
  have hQ : Q ≠ 0 := by intro h; simp [h] at hdeg; omega
  have hD : P.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have simple : Q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! hz
    obtain ⟨hr, hc⟩ := (one_lt_rootMultiplicity_iff_isRoot hQ).mp hz
    have he : P.eval z = w := by simpa [Q, Polynomial.IsRoot, sub_eq_zero] using hr
    have hdz : P.derivative.IsRoot z := by simpa [Q] using hc
    exact hw (Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hD).mpr hdz), he⟩)
  let roots := Q.roots.toFinset
  have total : roots.card = P.natDegree := by
    rw [show roots = Q.roots.toFinset from rfl, Multiset.toFinset_card_of_nodup simple,
      ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, hdeg]
  have heval {z : ℂ} (hz : z ∈ roots) : P.eval z = w := by
    simpa [Q, Polynomial.IsRoot, sub_eq_zero] using (mem_roots hQ).mp (Multiset.mem_toFinset.mp hz)
  have hin : (roots.filter fun z => ‖z‖ < 1).card ≤ p := by
    have hsub : (↑(roots.filter fun z => ‖z‖ < 1) : Set ℂ) ⊆
        {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w} := by
      intro z hz
      obtain ⟨hzr, hzn⟩ := Finset.mem_filter.mp hz
      exact ⟨mem_ball_zero_iff.mpr hzn, heval hzr⟩
    have hc := (Set.encard_le_encard hsub).trans (hv w)
    exact_mod_cast hc
  have hcard := Finset.card_filter_add_card_filter_not (s := roots) (fun z => ‖z‖ < 1)
  refine ⟨roots.filter (fun z => ¬ ‖z‖ < 1), by omega, ?_⟩
  intro u hu
  exact ⟨le_of_not_gt (Finset.mem_filter.mp hu).2, heval (Finset.mem_filter.mp hu).1⟩

lemma exterior_pair_eventually (P : Polynomial ℂ) (p : ℕ) (hd : P.natDegree = p + 2)
    (hv : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ p) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0, ∃ x y : ℂ, x ≠ y ∧ 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧ P.eval x = w ∧ P.eval y = w := by
  filter_upwards [exterior_roots_eventually P p (by omega) hv] with w hw
  obtain ⟨outside, hc, hout⟩ := hw
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < outside.card by omega)
  exact ⟨x, y, hxy, (hout x hx).1, (hout y hy).1, (hout x hx).2, (hout y hy).2⟩

lemma reciprocal_root_eq (Q : Polynomial ℂ) {p : ℕ} (hd : Q.natDegree = p + 2)
    {z : ℂ} (hz : Q.eval z = 0) (hn : z ≠ 0) :
    (∑ j ∈ range (p+1), Q.coeff j * (z⁻¹)^(p+2-j)) +
      Q.coeff (p+1) * z⁻¹ + Q.coeff (p+2) = 0 := by
  have hres : ∑ j ∈ range (p+2+1), Q.coeff j * (z⁻¹)^(p+2-j) = 0 := by
    calc _ = (∑ j ∈ range (p+2+1), Q.coeff j * z^j) * (z⁻¹)^(p+2) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j hj
            have hjd : j ≤ p+2 := Nat.lt_succ_iff.mp (mem_range.mp hj)
            rw [inv_pow_sub₀ hn hjd, inv_pow]
            ring
         _ = 0 := by rw [← Polynomial.eval_eq_sum_range' (by omega), hz, zero_mul]
  simpa [Finset.sum_range_succ, Nat.add_assoc] using hres

/-- Subtract the reversed polynomial evaluated at the two reciprocal roots
and bound the divided difference of each power by its exponent. -/
lemma penultimate_of_roots (Q : Polynomial ℂ) {p : ℕ} (hd : Q.natDegree = p+2)
    {x y : ℂ} (hxy : x ≠ y) (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖)
    (hxr : Q.eval x = 0) (hyr : Q.eval y = 0) :
    ‖Q.coeff (p+1)‖ ≤ ∑ j ∈ range (p+1), ‖Q.coeff j‖ * (p+2-j : ℕ) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
  let s := x⁻¹
  let t := y⁻¹
  have hst : s - t ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hxy)
  have hs : ‖s‖ ≤ 1 := by simpa [s, norm_inv] using inv_le_one_of_one_le₀ hx
  have ht : ‖t‖ ≤ 1 := by simpa [t, norm_inv] using inv_le_one_of_one_le₀ hy
  let G (m : ℕ) : ℂ := ∑ i ∈ range m, s^i * t^(m-1-i)
  have hG (m : ℕ) : G m * (s-t) = s^m - t^m := geom_sum₂_mul s t m
  have hb (m : ℕ) : ‖G m‖ ≤ m := by
    calc ‖G m‖ ≤ ∑ i ∈ range m, ‖s^i * t^(m-1-i)‖ := norm_sum_le _ _
         _ ≤ ∑ _i ∈ range m, (1 : ℝ) := by
           apply Finset.sum_le_sum
           intro i _
           rw [norm_mul, norm_pow, norm_pow]
           exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hs) (by positivity)
             (pow_le_one₀ (norm_nonneg _) ht)
         _ = _ := by simp
  have h1 := reciprocal_root_eq Q hd hxr hx0
  have h2 := reciprocal_root_eq Q hd hyr hy0
  have hsum : (∑ j ∈ range (p+1), Q.coeff j * G (p+2-j)) * (s-t) =
      (∑ j ∈ range (p+1), Q.coeff j * s^(p+2-j)) -
      (∑ j ∈ range (p+1), Q.coeff j * t^(p+2-j)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, hG, mul_sub]
  have heq : Q.coeff (p+1) = -(∑ j ∈ range (p+1), Q.coeff j * G (p+2-j)) := by
    apply mul_right_cancel₀ hst
    rw [neg_mul, hsum]
    dsimp [s,t]; linear_combination h1 - h2
  rw [heq, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

/-- Passing to the limit over regular values also covers boundary roots
and multiple roots in the fiber over zero. -/
lemma penultimate_le_sum (P : Polynomial ℂ) {p : ℕ} (hd : P.natDegree = p+2)
    (hv : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ p) :
    ‖P.coeff (p+1)‖ ≤ ∑ j ∈ range (p+1), ‖P.coeff j‖ * (p+2-j : ℕ) := by
  have hlim (j : ℕ) : Tendsto (fun w : ℂ => ‖(P - C w).coeff j‖) (𝓝[≠] 0) (𝓝 ‖P.coeff j‖) := by
    have hc : Continuous (fun w : ℂ => ‖(P - C w).coeff j‖) := by
      by_cases hj : j = 0
      · subst j; simp only [coeff_sub, coeff_C_zero]; fun_prop
      · simpa [coeff_sub, coeff_C, hj] using (continuous_const : Continuous (fun _ : ℂ => ‖P.coeff j‖))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  apply le_of_tendsto_of_tendsto (hlim _) (tendsto_finsetSum _ fun j _ => (hlim j).mul tendsto_const_nhds)
  filter_upwards [exterior_pair_eventually P p hd hv] with w hpair
  obtain ⟨x, y, hxy, hx, hy, hxw, hyw⟩ := hpair
  exact penultimate_of_roots (P - C w) (natDegree_sub_C.trans hd) hxy hx hy
    (by simp [hxw]) (by simp [hyw])

lemma choose_lower {a b : ℕ} (h : a+2 ≤ b) :
    ((a : ℝ)+2)*((a : ℝ)+1) ≤ 2*(b.choose a : ℝ) := by
  have hchoose : ((a+2).choose 2 : ℝ) ≤ (b.choose a : ℝ) := by
    rw [← Nat.choose_symm_add (a := a) (b := 2)]
    exact_mod_cast Nat.choose_le_choose a h
  rw [Nat.cast_choose_two ℝ] at hchoose
  push_cast at hchoose
  linarith

lemma first_weight {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    ((p+2-k : ℕ) : ℝ) ≤ (2 * k * (p + 1 + p).factorial : ℝ) /
      ((p - k).factorial * (p + k).factorial * (p + 1 - p - 1).factorial *
        (((p + 1 : ℕ) : ℝ) ^ 2 - k ^ 2)) := by
  let c := (p+1+p).choose (p+k)
  have hcoef : (((p+2-k : ℕ) : ℝ) * ((p : ℝ)+k+1)) ≤ 2*k*c := by
    by_cases h : k = p
    · subst k
      have hc : (p : ℝ)+p+1 ≤ c := by
        exact_mod_cast (show p+p+1 ≤ c by simp [c, show p+1+p = (p+p)+1 by omega])
      have hp : (1:ℝ) ≤ p := by exact_mod_cast hk
      rw [show p+2-p = 2 by omega, Nat.cast_ofNat]
      calc _ ≤ 2 * (c : ℝ) := by gcongr
           _ ≤ 2 * (p:ℝ) * c := by gcongr; linarith
    · have hbin := choose_lower (a := p+k) (b := p+1+p) (by omega)
      change _ ≤ 2*(c : ℝ) at hbin
      push_cast at hbin
      have hpk : k ≤ p+2 := by omega
      rw [Nat.cast_sub hpk]; push_cast
      calc _ ≤ ((p : ℝ)+k+2)*((p : ℝ)+k+1) := by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) k]
           _ ≤ 2*(c : ℝ) := hbin
           _ ≤ 2*(k : ℝ)*c := by gcongr; exact_mod_cast (show 2 ≤ 2*k by omega)
  have hf := Nat.choose_mul_factorial_mul_factorial (show p+k ≤ p+1+p by omega)
  rw [show p+1+p-(p+k) = (p-k)+1 by omega, Nat.factorial_succ] at hf
  change c * _ * _ = _ at hf
  have hfr : (c : ℝ) * (p+k).factorial * (((p-k : ℕ) : ℝ)+1) * (p-k).factorial =
      (p+1+p).factorial := by exact_mod_cast (by simpa only [← Nat.mul_assoc] using hf)
  have hs : ((p+1 : ℕ) : ℝ)^2 - k^2 = (((p-k : ℕ) : ℝ)+1)*((p : ℝ)+k+1) := by
    rw [Nat.cast_sub hkp]; push_cast; ring
  rw [hs, show p+1-p-1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one,
    le_div_iff₀ (by positivity), ← hfr]
  calc _ = ((p-k).factorial * (p+k).factorial * (((p-k : ℕ) : ℝ)+1)) *
              (((p+2-k : ℕ) : ℝ)*((p : ℝ)+k+1)) := by ring
       _ ≤ _ * (2*k*c) := by gcongr
       _ = _ := by ring

lemma second_weight {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p) :
    ((p+3-k : ℕ) : ℝ) ≤ (2 * k * (p + 2 + p).factorial : ℝ) /
      ((p - k).factorial * (p + k).factorial * (p + 2 - p - 1).factorial *
        (((p + 2 : ℕ) : ℝ) ^ 2 - k ^ 2)) := by
  let c := (p+2+p).choose (p+k)
  have hb := choose_lower (a := p+k) (b := p+2+p) (by omega)
  change _ ≤ 2*(c : ℝ) at hb
  push_cast at hb
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hnk : (p+3-k : ℕ) = (p-k)+3 := by omega
  have hcomp : ((p-k : ℕ) : ℝ) + 3 ≤ (((p-k : ℕ) : ℝ)+1)*((p : ℝ)+k+1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p-k)) (show (0:ℝ) ≤ p+k by positivity)]
  have hcoef : ((p+3-k : ℕ) : ℝ) * ((p : ℝ)+k+2) ≤ 2*k*c*(((p-k : ℕ) : ℝ)+1) := by
    rw [hnk]; push_cast
    calc _ ≤ ((((p-k : ℕ) : ℝ)+1)*((p : ℝ)+k+1))*((p : ℝ)+k+2) := by gcongr
         _ = (((p-k : ℕ) : ℝ)+1)*(((p : ℝ)+k+2)*((p : ℝ)+k+1)) := by ring
         _ ≤ (((p-k : ℕ) : ℝ)+1)*(2*c) := by gcongr
         _ ≤ _ := by
           rw [mul_comm _ (2*(c:ℝ))]; gcongr; exact_mod_cast (show 2 ≤ 2*k by omega)
  have hf := Nat.choose_mul_factorial_mul_factorial (show p+k ≤ p+2+p by omega)
  rw [show p+2+p-(p+k) = ((p-k)+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ (p-k)] at hf
  change c * _ * _ = _ at hf
  have hfr : (c : ℝ) * (p+k).factorial * ((((p-k : ℕ) : ℝ)+1)+1) *
      (((p-k : ℕ) : ℝ)+1) * (p-k).factorial = (p+2+p).factorial := by
    exact_mod_cast (by simpa only [← Nat.mul_assoc] using hf)
  have hs : ((p+2 : ℕ) : ℝ)^2 - k^2 = ((((p-k : ℕ) : ℝ)+1)+1)*((p : ℝ)+k+2) := by
    rw [Nat.cast_sub hkp]; push_cast; ring
  rw [hs, show p+2-p-1 = 1 by omega, Nat.factorial_one, Nat.cast_one, mul_one,
    le_div_iff₀ (by positivity), ← hfr]
  calc _ = ((p-k).factorial * (p+k).factorial * ((((p-k : ℕ) : ℝ)+1)+1)) *
              (((p+3-k : ℕ) : ℝ)*((p : ℝ)+k+2)) := by ring
       _ ≤ _ * (2*k*c*(((p-k : ℕ) : ℝ)+1)) := by gcongr
       _ = _ := by ring

lemma taylor_coeff_eval (P : Polynomial ℂ) (j : ℕ) :
    GoodmanConjecture.coeff P.eval j = P.coeff j := by
  have hIter (m : ℕ) : iteratedDeriv m P.eval = (derivative^[m] P).eval := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext x
      exact Polynomial.deriv _
  rw [GoodmanConjecture.coeff, hIter]
  change ((derivative^[j] P).eval 0) / _ = _
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul, Nat.factorial_ne_zero]

/-- The full Goodman inequality when the degree is at most `p + 2`, or the
requested coefficient is above the degree. Only the upper valence is needed. -/
lemma polynomial_bound_of_degree (P : Polynomial ℂ) (p n : ℕ) (hp : 2 ≤ p) (hn : p < n)
    (hz : P.coeff 0 = 0) (hv : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ p)
    (hd : P.natDegree ≤ p + 2 ∨ P.natDegree < n) :
    ‖GoodmanConjecture.coeff P.eval n‖ ≤ goodmanBound P.eval p n := by
  simp only [goodmanBound, taylor_coeff_eval]
  by_cases hdegree : n ≤ P.natDegree
  · have hlow : P.natDegree ≤ p+2 := by omega
    have drop_zero (F : ℕ → ℝ) (hF : F 0 = 0) :
        ∑ j ∈ range (p+1), F j = ∑ j ∈ Icc 1 p, F j := by
      have hrange : range (p+1) = insert 0 (Icc 1 p) := by
        ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), hF, zero_add]
    have hp1 : ‖P.coeff (p+1)‖ ≤ ∑ j ∈ Icc 1 p, ‖P.coeff j‖ * (p+2-j : ℕ) := by
      by_cases htop : P.natDegree = p+2
      · have hb := penultimate_le_sum P htop hv
        rwa [drop_zero _ (by simp [hz])] at hb
      · have hdn : P.natDegree = p+1 := by omega
        have hb := leading_le_sum P p (hn.trans_le hdegree) hv
        rw [hdn, drop_zero _ (by simp [hz])] at hb
        refine hb.trans (Finset.sum_le_sum fun j hj => ?_)
        apply le_mul_of_one_le_right (norm_nonneg _)
        exact_mod_cast (show 1 ≤ p+2-j by have := (mem_Icc.mp hj).2; omega)
    rcases (show n = p+1 ∨ n = p+2 by omega) with rfl | rfl
    · refine hp1.trans (Finset.sum_le_sum fun k hk => ?_)
      rw [mul_comm ‖P.coeff k‖]
      exact mul_le_mul_of_nonneg_right (first_weight (mem_Icc.mp hk).1 (mem_Icc.mp hk).2) (norm_nonneg _)
    · have hdn : P.natDegree = p+2 := by omega
      have hb := leading_le_sum P p (hn.trans_le hdegree) hv
      rw [hdn, Finset.sum_range_succ, drop_zero _ (by simp [hz])] at hb
      refine (hb.trans (add_le_add le_rfl hp1)).trans ?_
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k hk
      have hkp := (mem_Icc.mp hk).2
      have hw := second_weight hp (mem_Icc.mp hk).1 hkp
      calc _ = ((p+3-k : ℕ) : ℝ) * ‖P.coeff k‖ := by
             rw [show p+3-k = (p+2-k)+1 by omega, Nat.cast_add, Nat.cast_one]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hdegree), norm_zero]
    apply Finset.sum_nonneg
    intro k hk
    have hkn : (k : ℝ) < n := by exact_mod_cast ((Finset.mem_Icc.mp hk).2.trans_lt hn)
    have hsq : 0 ≤ (n : ℝ)^2 - k^2 := sub_nonneg.mpr (by gcongr)
    positivity

lemma exterior_triple (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (hv : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ 2) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0, ∃ x y t : ℂ, x ≠ y ∧ x ≠ t ∧ y ≠ t ∧
      1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧ 1 ≤ ‖t‖ ∧ P.eval x = w ∧ P.eval y = w ∧ P.eval t = w := by
  filter_upwards [exterior_roots_eventually P 2 (by omega) (by exact_mod_cast hv)] with w hw
  obtain ⟨outside, hsize, hh⟩ := hw
  have hc : 2 < outside.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < outside.card)
  have hcard' : 1 < (outside.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy, t, ht, hyt⟩ := Finset.one_lt_card.mp hcard'
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨htx, ht⟩ := Finset.mem_erase.mp ht
  exact ⟨x,y,t,hyx.symm,htx.symm,hyt,(hh x hx).1,(hh y hy).1,(hh t ht).1,
    (hh x hx).2,(hh y hy).2,(hh t ht).2⟩

private lemma mul_le_unit {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ hx (norm_nonneg _) hy

private lemma bound_add {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x+y‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add hx hy)

/-- The second divided difference at three distinct reciprocal roots bounds the cubic coefficient. -/
lemma third_of_roots (Q : Polynomial ℂ) (hd : Q.natDegree = 5) {x y t : ℂ}
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (ht : 1 ≤ ‖t‖)
    (hxr : Q.eval x = 0) (hyr : Q.eval y = 0) (htr : Q.eval t = 0) :
    ‖Q.coeff 3‖ ≤ 10*‖Q.coeff 0‖ + 6*‖Q.coeff 1‖ + 3*‖Q.coeff 2‖ := by
  let s := x⁻¹
  let u := y⁻¹
  let v := t⁻¹
  have hs : ‖s‖ ≤ 1 := by simpa [s] using inv_le_one_of_one_le₀ hx
  have hu : ‖u‖ ≤ 1 := by simpa [u] using inv_le_one_of_one_le₀ hy
  have hv : ‖v‖ ≤ 1 := by simpa [v] using inv_le_one_of_one_le₀ ht
  let A (z : ℂ) := Q.coeff 0*z^5 + Q.coeff 1*z^4 + Q.coeff 2*z^3 +
    Q.coeff 3*z^2 + Q.coeff 4*z + Q.coeff 5
  have ev (z : ℂ) (hz : 1 ≤ ‖z‖) (hr : Q.eval z = 0) : A z⁻¹ = 0 := by
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    simpa [A, Finset.sum_range_succ] using reciprocal_root_eq (p := 3) Q hd hr hz0
  let H (k : ℕ) : ℂ := ∑ i ∈ range (k+1), ∑ j ∈ range (k+1-i),
    s^i * u^j * v^(k-i-j)
  have boundH (k : ℕ) : ‖H k‖ ≤ ∑ i ∈ range (k+1), ((k+1-i : ℕ) : ℝ) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _j ∈ range (k+1-i), (1 : ℝ) := by
           apply Finset.sum_le_sum
           intro j _
           apply mul_le_unit
           · apply mul_le_unit <;> rw [norm_pow]
             · exact pow_le_one₀ (norm_nonneg _) hs
             · exact pow_le_one₀ (norm_nonneg _) hu
           · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv
         _ = _ := by simp
  have b1 : ‖H 1‖ ≤ 3 := by
    have hb := boundH 1
    norm_num [sum_range_succ] at hb
    exact hb
  have b2 : ‖H 2‖ ≤ 6 := by
    have hb := boundH 2
    norm_num [sum_range_succ] at hb
    exact hb
  have b3 : ‖H 3‖ ≤ 10 := by
    have hb := boundH 3
    norm_num [sum_range_succ] at hb
    exact hb
  have hu1 : s-u ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hxy)
  have hu2 : s-v ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hxt)
  have hu3 : u-v ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hyt)
  let L := Q.coeff 3 + Q.coeff 0*H 3 + Q.coeff 1*H 2 + Q.coeff 2*H 1
  have hz : L * ((s-u)*(s-v)*(u-v)) = 0 := by
    have e1 : A s = 0 := ev x hx hxr
    have e2 : A u = 0 := ev y hy hyr
    have e3 : A v = 0 := ev t ht htr
    dsimp only [A] at e1 e2 e3
    simp only [L, H, sum_range_succ, sum_range_zero, zero_add]
    norm_num1
    linear_combination (u-v)*e1 - (s-v)*e2 + (s-u)*e3
  have hL : L = 0 := (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (mul_ne_zero hu1 hu2) hu3)
  have hid : Q.coeff 3 = -(Q.coeff 0*H 3 + Q.coeff 1*H 2 + Q.coeff 2*H 1) := by
    dsimp [L] at hL
    linear_combination hL
  rw [hid, norm_neg]
  have hprod (c z : ℂ) (B : ℝ) (h : ‖z‖ ≤ B) : ‖c*z‖ ≤ B * ‖c‖ := by
    rw [norm_mul, mul_comm B]; gcongr
  exact bound_add (bound_add (hprod _ _ _ b3) (hprod _ _ _ b2)) (hprod _ _ _ b1)

/-- Letting a regular target tend to zero removes the constant-coefficient contribution. -/
lemma quintic_third (P : Polynomial ℂ) (hd : P.natDegree = 5) (h0 : P.coeff 0 = 0)
    (hv : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ 2) :
    ‖P.coeff 3‖ ≤ 6*‖P.coeff 1‖ + 3*‖P.coeff 2‖ := by
  have H : ∀ᶠ w : ℂ in 𝓝[≠] 0,
      ‖P.coeff 3‖ ≤ 10*‖w‖ + 6*‖P.coeff 1‖ + 3*‖P.coeff 2‖ := by
    filter_upwards [exterior_triple P hd hv] with w hw
    obtain ⟨x,y,t,hxy,hxt,hyt,hx,hy,ht,hxr,hyr,htr⟩ := hw
    simpa [coeff_sub, coeff_C, h0] using third_of_roots (P-C w) (natDegree_sub_C.trans hd)
      hxy hxt hyt hx hy ht (by simp [hxr]) (by simp [hyr]) (by simp [htr])
  have hc : Continuous (fun w : ℂ => 10*‖w‖ + 6*‖P.coeff 1‖ + 3*‖P.coeff 2‖) := by fun_prop
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))) H

/-- For quintics only the third coefficient with first coefficient strictly larger in norm
than the second can violate Goodman's bivalent estimates. -/
theorem quintic_goodman (P : Polynomial ℂ) (n : ℕ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0)
    (hv : ∀ w : ℂ, {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ 2)
    (hn : 2 < n) (hcase : n ≠ 3 ∨ ‖P.coeff 1‖ ≤ ‖P.coeff 2‖) :
    ‖GoodmanConjecture.coeff P.eval n‖ ≤ goodmanBound P.eval 2 n := by
  by_cases hn' : 5 < n
  · exact polynomial_bound_of_degree P 2 n le_rfl hn h0 (by exact_mod_cast hv) (Or.inr (hd ▸ hn'))
  have h3 := quintic_third P hd h0 hv
  have h4 := penultimate_le_sum P (p := 3) hd (fun w => (hv w).trans (by norm_num))
  have h5 := leading_le_sum P 2 (by omega) (by exact_mod_cast hv)
  norm_num [sum_range_succ, hd, h0] at h4 h5
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [goodmanBound, taylor_coeff_eval, hI] at ⊢
  interval_cases n
  all_goals norm_num [Nat.factorial, Finset.sum_insert, Finset.sum_singleton] at *
  all_goals linarith [norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2)]

theorem main : H1 → H2 → OMA.R_GoodmanConjecture_goodman_conjecture_R1.H2 := by
  intro hsections hpoly f p n hp hf hzero hn
  let weight (k : ℕ) : ℝ := (2 * k * (n + p).factorial : ℝ) /
    ((p - k).factorial * (p + k).factorial * (n - p - 1).factorial *
      ((n : ℝ) ^ 2 - k ^ 2))
  have radial : ∀ᶠ r : ℝ in 𝓝[<] 1,
      ‖coeff f n‖ * r ^ n ≤ ∑ k ∈ Finset.Icc 1 p, weight k * (‖coeff f k‖ * r ^ k) := by
    filter_upwards [hsections f p hp hf hzero,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with r hsec hr
    obtain ⟨m, hm, hval, w, hw⟩ := hsec n
    let P : Polynomial ℂ := ∑ j ∈ Finset.range (m + 1),
      Polynomial.monomial j (coeff f j * (r : ℂ) ^ j)
    have hc (j : ℕ) (hj : j ≤ m) : P.coeff j = coeff f j * (r : ℂ) ^ j := by
      classical
      simp [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hj]
    have hv (w : ℂ) : {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard ≤ p := by
      simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_pow, mul_assoc] using hval w
    have he : {z ∈ Metric.ball (0 : ℂ) 1 | P.eval z = w}.encard = p := by
      simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_pow, mul_assoc] using hw
    have hz : P.coeff 0 = 0 := by simp [hc 0 (Nat.zero_le _), GoodmanConjecture.coeff, hzero.map_zero]
    have hnorm (j : ℕ) (hj : j ≤ m) : ‖P.coeff j‖ = ‖coeff f j‖ * r ^ j := by
      simp [hc j hj, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have polyBound : ‖P.coeff n‖ ≤ ∑ k ∈ Finset.Icc 1 p, weight k * ‖P.coeff k‖ := by
      by_cases hcase : p + 3 ≤ P.natDegree ∧ n ≤ P.natDegree
      · by_cases hard : p = 2 → P.natDegree = 5 → n = 3 ∧ ‖P.coeff 2‖ < ‖P.coeff 1‖
        · exact hpoly P p n hp hn hcase.1 hcase.2 hard hz hv ⟨w, he⟩
        · push Not at hard
          obtain ⟨rfl, hd5, hfail⟩ := hard
          have hsmall : n ≠ 3 ∨ ‖P.coeff 1‖ ≤ ‖P.coeff 2‖ := by
            by_cases h : n = 3
            · exact Or.inr (by simpa [h] using hfail)
            · exact Or.inl h
          simpa only [goodmanBound, taylor_coeff_eval, weight] using quintic_goodman P n hd5 hz hv hn hsmall
      · simpa only [goodmanBound, taylor_coeff_eval, weight] using
          polynomial_bound_of_degree P p n hp hn hz hv (by omega)
    calc
      ‖coeff f n‖ * r ^ n = ‖P.coeff n‖ := (hnorm n hm).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 p, weight k * ‖P.coeff k‖ := polyBound
      _ = _ := Finset.sum_congr rfl fun k hk => by
        rw [hnorm k ((Finset.mem_Icc.mp hk).2.trans (hn.le.trans hm))]
  have hrad : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hlim (j : ℕ) : Tendsto (fun r : ℝ => ‖coeff f j‖ * r ^ j) (𝓝[<] 1) (𝓝 ‖coeff f j‖) := by
    simpa using (tendsto_const_nhds (x := ‖coeff f j‖)).mul
      (hrad.pow j)
  exact le_of_tendsto_of_tendsto (hlim n)
    (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hlim k))
    radial

end OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1
