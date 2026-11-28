import OMAStatements.S_arxiv_2606_30287

/-! Exponential tilting for a distinguished coordinate of a weighted Bernoulli sum. -/
namespace WeightedBernoulli.Tilt
open Finset Filter Topology OMA.S_arxiv_2606_30287

private noncomputable def atom {m : ℕ} (r : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i, if x i then r i else 1-r i

private noncomputable def E {m : ℕ} (r : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x, atom r x * f x

private def z {m : ℕ} (w r : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ i, w i * ((if x i then 1 else 0) - r i)

private lemma splitE {m : ℕ} (r : Fin (m+1) → ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
    E r f = (1-r 0)*E (fun i => r i.succ) (fun x => f (Fin.cons false x)) +
      r 0*E (fun i => r i.succ) (fun x => f (Fin.cons true x)) := by
  unfold E atom
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_bool, Finset.mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

private lemma Ec {m : ℕ} (r : Fin m → ℝ) (c : ℝ) : E r (fun _ => c) = c := by
  induction m with
  | zero => simp [E, atom, Finset.univ_unique]
  | succ m ih => rw [splitE, ih]; ring

private lemma Ea {m : ℕ} (r : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) :
    E r (fun x => f x + g x) = E r f + E r g := by simp [E, mul_add, Finset.sum_add_distrib]

private lemma Em {m : ℕ} (r : Fin m → ℝ) (c : ℝ) (f : (Fin m → Bool) → ℝ) :
    E r (fun x => c*f x) = c*E r f := by
  unfold E
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private lemma zcons {m : ℕ} (w r : Fin (m+1) → ℝ) (v : Bool) (x : Fin m → Bool) :
    z w r (Fin.cons v x) = w 0*((if v then 1 else 0)-r 0) +
      z (fun i => w i.succ) (fun i => r i.succ) x := by simp [z, Fin.sum_univ_succ]

private lemma moments {m : ℕ} (w r : Fin m → ℝ) :
    E r (z w r) = 0 ∧ E r (fun x => (z w r x)^2) = ∑ i, (w i)^2*r i*(1-r i) := by
  induction m with
  | zero => simp [E, z]
  | succ m ih =>
    let W := fun i : Fin m => w i.succ
    let R := fun i : Fin m => r i.succ
    obtain ⟨mean,var⟩ := ih W R
    have lin (c : ℝ) : E R (fun x => c+z W R x) = c := by rw [Ea, Ec,mean,add_zero]
    have quad (c : ℝ) : E R (fun x => (c+z W R x)^2) = c^2 + ∑ i, (W i)^2*R i*(1-R i) := by
      simp_rw [show ∀ y : ℝ, (c+y)^2 = c^2+(2*c)*y+y^2 by intro; ring]
      rw [Ea, Ea, Ec, Em, mean, var]; ring
    constructor
    · rw [splitE]; simp only [zcons, Bool.false_eq_true, if_false, if_true]
      change (1-r 0)*E R (fun x => _+z W R x) + r 0*E R (fun x => _+z W R x) = 0
      rw [lin,lin]; ring
    · rw [splitE, Fin.sum_univ_succ]; simp only [zcons, Bool.false_eq_true, if_false, if_true]
      change (1-r 0)*E R (fun x => (_+z W R x)^2) + r 0*E R (fun x => (_+z W R x)^2) = _
      rw [quad,quad]; dsimp only [R,W]; ring

private noncomputable def fac (p t : ℝ) := (1-p)*Real.exp (-(p*t)) + p*Real.exp ((1-p)*t)

private lemma fac_pos {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (t : ℝ) : 0 < fac p t := by
  unfold fac
  positivity [show 0 ≤ 1-p by linarith]

private lemma reflect {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (ht : 0 ≤ t) :
    fac p (-t) ≤ fac p t := by
  let F := fun u : ℝ => p*Real.sinh ((1-p)*u) - (1-p)*Real.sinh (p*u)
  have deriv (u : ℝ) : HasDerivAt F
      (p*(1-p)*(Real.cosh ((1-p)*u)-Real.cosh (p*u))) u := by
    dsimp [F]
    convert (((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).const_mul (1-p))).const_mul p).sub
      (((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).const_mul p)).const_mul (1-p)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have mono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun u _ => (deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (deriv u).differentiableAt.differentiableWithinAt)
    intro u hu
    have u0 : 0 ≤ u := interior_subset hu
    rw [(deriv u).deriv]
    have cu : Real.cosh (p*u) ≤ Real.cosh ((1-p)*u) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (mul_nonneg hp u0), abs_of_nonneg (mul_nonneg (by linarith) u0)]
      exact mul_le_mul_of_nonneg_right (by linarith) u0
    positivity [sub_nonneg.mpr cu, show 0 ≤ 1-p by linarith]
  have res := mono (show 0 ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (le_refl _)) ht ht
  simp [F, Real.sinh_eq, fac] at res ⊢
  linarith

private noncomputable def bias (p u : ℝ) := p*Real.exp ((1-p)*u) / fac p u

private lemma bias_cases {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) (v : Bool) :
    fac p u * (if v then bias p u else 1-bias p u) =
    (if v then p else 1-p) * Real.exp (u*((if v then 1 else 0)-p)) := by
  have nz := (fac_pos hp hp' u).ne'
  cases v <;> simp only [Bool.false_eq_true, if_false, if_true, zero_sub, bias]
  · field_simp [nz]
    unfold fac
    ring
  · field_simp [nz]

private lemma bias_bounds {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) :
    0 ≤ bias p u ∧ bias p u ≤ 1 := by
  constructor
  · exact div_nonneg (mul_nonneg hp.le (Real.exp_pos _).le) (fac_pos hp hp' u).le
  · apply (div_le_one (fac_pos hp hp' u)).mpr
    unfold fac
    linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-(p*u))).le]

private lemma bias_alt {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (u : ℝ) :
    bias p u = p/(p + (1-p)*Real.exp (-u)) := by
  have pos : 0 < p + (1-p)*Real.exp (-u) := by
    linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-u)).le]
  unfold bias
  apply (div_eq_div_iff (fac_pos hp hp' u).ne' pos.ne').mpr
  unfold fac
  rw [show -(p*u) = (1-p)*u + (-u) by ring, Real.exp_add]; ring

private lemma set_mean {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    {p d : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 ≤ d) (hmax : d < ∑ i, w i*(1-p)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∑ i, w i*(bias p (t*w i)-p) = d := by
  let F (t : ℝ) := ∑ i, w i*(p/(p+(1-p)*Real.exp (-(t*w i)))-p)
  have pos (i : Fin m) (t : ℝ) : 0 < p+(1-p)*Real.exp (-(t*w i)) := by
    linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (Real.exp_pos (-(t*w i))).le]
  have cont : Continuous F := by
    unfold F
    fun_prop (disch := intro t; exact (pos _ t).ne')
  have lim : Tendsto F atTop (𝓝 (∑ i, w i*(1-p))) := by
    apply tendsto_finsetSum
    intro i _
    have ex : Tendsto (fun t : ℝ => Real.exp (-(t*w i))) atTop (𝓝 0) := by
      simpa only [mul_comm (w i),Function.comp_def,id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (hw i))
    have den := (tendsto_const_nhds (x := p)).add (ex.const_mul (1-p))
    have den' : Tendsto (fun t : ℝ => p+(1-p)*Real.exp (-(t*w i))) atTop (𝓝 p) := by simpa using den
    have ratio := (tendsto_const_nhds (x := p)).div den' hp.ne'
    simpa [hp.ne'] using (ratio.sub_const p).const_mul (w i)
  obtain ⟨b,hb,hFb⟩ := ((eventually_ge_atTop (0:ℝ)).and (lim.eventually_const_lt hmax)).exists
  have start : F 0 = 0 := by simp [F]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hb cont.continuousOn
    (show d ∈ Set.Icc (F 0) (F b) from ⟨by rwa [start],hFb.le⟩)
  exact ⟨t,ht.1,by simpa only [bias_alt hp hp'] using eq⟩

private noncomputable def M {m : ℕ} (w : Fin m → ℝ) (p t : ℝ) := ∏ i, fac p (t*w i)

private lemma change_atom {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (t : ℝ) (x : Fin m → Bool) :
    M w p t * atom (fun i => bias p (t*w i)) x =
      atom (fun _ => p) x * Real.exp (t*z w (fun _ => p) x) := by
  unfold M atom z
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [bias_cases hp hp']
  ring_nf

private lemma mgf {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (t : ℝ) :
    E (fun _ => p) (fun x => Real.exp (t*z w (fun _ => p) x)) = M w p t := by
  unfold E
  simp_rw [← change_atom w hp hp' t, ← Finset.mul_sum]
  have prob := Ec (fun i => bias p (t*w i)) 1
  simp only [E, mul_one] at prob
  rw [prob, mul_one]

private lemma mass_nonneg {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (x : Fin m → Bool) : 0 ≤ atom r x :=
  Finset.prod_nonneg fun i _ => by split <;> linarith [(hr i).1,(hr i).2]

private lemma E_le {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E r f ≤ E r g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (mass_nonneg hr x)

private lemma middle {m : ℕ} (w r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    {p d : ℝ} (hp' : p ≤ 1/2) (hd : 0 < d)
    (hv : (1-p)*(∑ i, (w i)^2) ≤ 4*(1-2*p)*d^2) :
    p ≤ (1-p)*E r (fun x => if |z w r x| < d then 1 else 0) := by
  let I := fun x => if |z w r x| < d then (1:ℝ) else 0
  have point (x) : d^2 + (-d^2)*I x ≤ (z w r x)^2 := by
    by_cases h : |z w r x| < d
    · simp [I,h,sq_nonneg]
    · simp only [I,if_neg h,mul_zero,add_zero]
      nlinarith only [sq_abs (z w r x), mul_nonneg
        (show 0 ≤ |z w r x|-d by linarith) (show 0 ≤ |z w r x|+d by positivity)]
  have ch := E_le hr point
  rw [Ea, Ec, Em, (moments w r).2] at ch
  have var : (∑ i, (w i)^2*r i*(1-r i)) ≤ (∑ i, (w i)^2)/4 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (sq_nonneg (w i)) (sq_nonneg (r i-1/2))]
  change p ≤ (1-p)*E r I
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  nlinarith only [hv, mul_le_mul_of_nonneg_left (ch.trans var) (show 0 ≤ 1-p by linarith)]

/-- Probability that the selected weight strictly exceeds the bias. -/
noncomputable def strictProb {m : ℕ} (w : Fin m → ℝ) (p : ℝ) : ℝ :=
  E (fun _ => p) (fun x => if p < (∑ i, w i * (if x i then 1 else 0)) then 1 else 0)

theorem strictProb_eq_sum {m : ℕ} (w : Fin m → ℝ) (p : ℝ) :
    strictProb w p = ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if p < (∑ i, w i * (if x i then 1 else 0)) then 1 else 0) := rfl

/-- A nonnegative sum with one sufficiently large coordinate satisfies the
weighted Bernoulli inequality. The comparison covers rare failures of the
distinguished coordinate, even when its weight is below the quota. -/
theorem strict_of_dominant_coordinate {m : ℕ} (w : Fin m → ℝ) (a p : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/3) (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (hs : a + ∑ i, w i = 1)
    (hvar : (1-p)*(∑ i, (w i)^2) ≤ (1-2*p)^3*a^2) :
    p ≤ strictProb (Fin.cons a w) p := by
  unfold strictProb
  let P := fun _ : Fin m => p
  let Y := z w P
  let H := fun x => if p*a < Y x then (1:ℝ) else 0
  let L := fun x => if Y x ≤ -((1-p)*a) then (1:ℝ) else 0
  have p1 : p ≤ 1 := by linarith
  have pe (x : Fin m → Bool) :
      Y x = (∑ i, w i*(if x i then 1 else 0)) - p*(∑ i,w i) := by
    simp only [Y,z,P,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_comm p]
  have split : E (fun _ => p) (fun x => if p < (∑ i, Fin.cons a w i * (if x i then 1 else 0)) then 1 else 0) =
      (1-p)*E P H + p*(1-E P L) := by
    change E (fun _ => p) (fun x => if p < ∑ i, Fin.cons a w i*(if x i then 1 else 0) then 1 else 0) = _
    rw [splitE]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
      if_true, mul_zero, zero_add, mul_one]
    have hi (x : Fin m → Bool) : (p < ∑ i, w i*(if x i then 1 else 0)) ↔ p*a < Y x := by
      rw [pe, show (∑ i,w i) = 1-a by linarith]; constructor <;> intro h <;> linarith
    simp_rw [hi]
    have lo (x : Fin m → Bool) : (if p < a + ∑ i,w i*(if x i then 1 else 0) then (1:ℝ) else 0) =
        1 + (-1)*L x := by
      dsimp only [L]; rw [pe,show (∑ i,w i) = 1-a by linarith]
      split_ifs <;> norm_num <;> linarith
    simp_rw [lo]
    rw [Ea, Ec, Em]
    dsimp only [P,H]; ring
  by_cases heavy : p < a
  · have eq : L = fun _ => 0 := by
      funext x
      have pos : 0 ≤ ∑ i, w i*(if x i then 1 else 0) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (by split <;> norm_num)
      simp only [L,pe,show (∑ i,w i) = 1-a by linarith]
      rw [if_neg (by linarith)]
    have h0 : 0 ≤ E P H := by
      rw [← Ec P 0]
      apply E_le (fun i => ⟨hp.le,p1⟩)
      intro x; dsimp only [H]; split <;> norm_num
    rw [split,eq,Ec]
    nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith) h0]
  have cap : a/2 < ∑ i, w i * (1-p) := by
    rw [← Finset.sum_mul,show (∑ i,w i) = 1-a by linarith]
    nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 1/3-a by linarith),
      mul_nonneg (show 0 ≤ 1/3-p by linarith) (show (0:ℝ) ≤ 2/3 by norm_num), show a ≤ 1/3 by linarith]
  obtain ⟨t,ht,center⟩ := set_mean w hw hp p1 (show 0 ≤ a/2 by positivity) cap
  let r := fun i => bias p (t*w i)
  let d := (1-2*p)*a/2
  let I := fun x => if |z w r x| < d then (1:ℝ) else 0
  let B := Real.exp (t*((1-p)*a))
  have shift (x : Fin m → Bool) : Y x = z w r x + a/2 := by
    dsimp only [Y,z]
    rw [← center, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [P,r]; ring
  have coverage : p ≤ (1-p)*E r I := by
    apply middle w r (fun i => bias_bounds hp p1 _) (by linarith)
      (show 0 < d from div_pos (mul_pos (by linarith) ha) (by norm_num))
    dsimp [d]; nlinarith only [hvar]
  have high (x : Fin m → Bool) : M w p t*(atom r x*I x) ≤ B*(atom P x*H x) := by
    have pos := mass_nonneg (r := P) (fun i => ⟨hp.le,p1⟩) x
    rw [← mul_assoc,change_atom w hp p1]
    by_cases h : |z w r x| < d
    · obtain ⟨l,u⟩ := abs_lt.mp h
      have yl : p*a < Y x := by rw [shift]; dsimp [d] at l; linarith
      have yu : Y x ≤ (1-p)*a := by rw [shift]; dsimp [d] at u; linarith
      simp only [I,H,if_pos h,if_pos yl,mul_one]
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left yu ht)) pos
    · simp only [I,if_neg h,mul_zero]
      apply mul_nonneg (Real.exp_pos _).le (mul_nonneg pos _)
      dsimp only [H]; split <;> norm_num
  have upper : M w p t*E r I ≤ B*E P H := by
    simpa only [E, Finset.mul_sum] using Finset.sum_le_sum (s := univ) (fun x _ => high x)
  have low (x : Fin m → Bool) : B*L x ≤ Real.exp ((-t)*Y x) := by
    by_cases h : Y x ≤ -((1-p)*a)
    · simp only [L,if_pos h,mul_one]
      apply Real.exp_le_exp.mpr
      calc t*((1-p)*a) ≤ t*(-Y x) := mul_le_mul_of_nonneg_left (by linarith) ht
           _ = (-t)*Y x := by ring
    · simpa [L,h] using (Real.exp_pos ((-t)*Y x)).le
  have lower := E_le (r := P) (fun i => ⟨hp.le,p1⟩) low
  rw [Em,mgf w hp p1] at lower
  have refl : M w p (-t) ≤ M w p t := by
    apply Finset.prod_le_prod (fun i _ => (fac_pos hp p1 _).le)
    intro i _
    rw [neg_mul]; exact reflect hp.le (by linarith) (mul_nonneg ht (hw i).le)
  have mm : 0 ≤ M w p t := Finset.prod_nonneg fun i _ => (fac_pos hp p1 _).le
  have cost : p*(B*E P L) ≤ (1-p)*(B*E P H) := by
    nlinarith only [mul_le_mul_of_nonneg_left (lower.trans refl) hp.le,
      mul_le_mul_of_nonneg_left coverage mm,
      mul_le_mul_of_nonneg_left upper (show 0 ≤ 1-p by linarith)]
  have odds : p*E P L ≤ (1-p)*E P H := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (t*((1-p)*a)))
    change B*_ ≤ B*_; linarith only [show B*(p*E P L) = p*(B*E P L) by ring,
      show B*((1-p)*E P H) = (1-p)*(B*E P H) by ring, cost]
  rw [split]; linarith

/-- The non-strict formulation used by the problem counts ties as successes. -/
theorem of_dominant_coordinate {m : ℕ} (w : Fin m → ℝ) (a p : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/3) (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (hs : a + ∑ i, w i = 1)
    (hvar : (1-p)*(∑ i, (w i)^2) ≤ (1-2*p)^3*a^2) :
    p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
  apply (strict_of_dominant_coordinate w a p hp hp' ha hw hs hvar).trans
  apply E_le (fun i => ⟨hp.le,show p ≤ 1 by linarith⟩)
  intro x
  split_ifs <;> norm_num; linarith

/-- A single constant sufficient for the whole range of positive biases up to one third. -/
theorem of_eighteen_squares {m : ℕ} (w : Fin m → ℝ) (a p : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/3) (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (hs : a + ∑ i, w i = 1) (hvar : 18*(∑ i, (w i)^2) ≤ a^2) :
    p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
  apply of_dominant_coordinate w a p hp hp' ha hw hs
  let b := 1-2*p
  have b0 : 0 ≤ b := by dsimp [b]; linarith
  have poly : 0 ≤ (3*b-1)*(12*b^2+4*b+1) := mul_nonneg
    (by dsimp only [b]; linarith) (by positivity)
  have coeff : 1-p ≤ 18*(1-2*p)^3 := by dsimp only [b] at poly; nlinarith only [poly]
  nlinarith only [mul_le_mul_of_nonneg_right coeff (sq_nonneg a),
    mul_le_mul_of_nonneg_left hvar (show 0 ≤ 1-p by linarith)]

/-- Exponential-tilt criterion in the original ordering of the weights. -/
theorem strict_of_coordinate {m : ℕ} (w : Fin m → ℝ) (i : Fin m) (p : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/3) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = 1)
    (hvar : (1-p)*(∑ j, if j=i then 0 else (w j)^2) ≤ (1-2*p)^3*(w i)^2) :
    p ≤ strictProb w p := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have shuffle : strictProb w p = strictProb (Fin.cons (w i) (fun j => w (i.succAbove j))) p := by
      unfold strictProb E atom
      conv_lhs => rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i)]
      conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Fin.insertNthEquiv_apply, Fin.consEquiv_apply]
      conv_lhs => rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
      conv_rhs => rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.cons_zero, Fin.cons_succ]
    rw [shuffle]
    rw [Fin.sum_univ_succAbove _ i] at hs
    rw [Fin.sum_univ_succAbove _ i] at hvar
    apply strict_of_dominant_coordinate _ _ _ hp hp' (hw i) (fun j => hw _) hs
    simpa only [if_true, Fin.succAbove_ne, if_false, zero_add] using hvar

end WeightedBernoulli.Tilt
