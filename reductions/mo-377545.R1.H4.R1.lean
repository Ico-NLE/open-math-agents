import OMAReductions.R_mo_377545_R1

/-!
Write t for the difference between the homotopy degree and sphere dimension.
Toda, Unstable 3-primary homotopy groups of spheres, (2.1.2) and Theorem 2.5,
gives the odd-primary splitting for even spheres and the odd-sphere support
below the first beta stem. In the support statement we need only the weak
dimension restriction m ≤ r for the family of stem 2(p-1)r-2.
https://math.mit.edu/~hrm/manuscripts/toda-unstable-3-primary.pdf

At 3 the Toda elements starting on S³ stabilize nontrivially in stems
4L-1. For stem 4L-2 use Gray's Theorem 12, in its ordinary homotopy group
form (also Bendersky and Davis, Compositions in the v1-periodic homotopy
groups of spheres, Section 6). The range there is L ≥ m+1+ν₃(L).
https://doi.org/10.1017/S0305004100061971

The odd-primary comparisons imply that every p-torsion group below stem
2p(p-1)-2 also has 3-torsion, for p ≥ 5 and sphere dimension ≥ 6.
The finite part of H1 uses Toda (2.1.8) and Isaksen--Wang--Xu, Table 1.
At 5, D lists the nonzero localized stable stems through 79, including
degree zero. To compare S^(2j-1) to S^(2j+1), the two fibration sequences
in (2.1.8) show that the kernel can be nonzero only if one of the groups
on S^(10j-1) and S^(10j+1) in stems t+2-8j and t+1-8j is nonzero.
For j ≥ 3 and t ≤ 79 both are in Serre's 5-primary stable range.
Iterate until stable. A contributing j satisfies 8j ≤ t+2, hence j ≤ 10.
https://doi.org/10.1007/s10240-023-00139-1

In stems 84 and 85 use the stable 3-local products β₁β₅ and β₁μ.
Both are nonzero by Ravenel, Table A3.4. Toda's diagrams on printed
pages 60 and 70 give a representative of β₁ on S⁵ and representatives
of β₅ and μ on S¹⁵. The 75-stem diagram is modulo A. Its stable
alpha subgroup comes from S³: in this stem the stable image of J
has order 3 (the index is 19), and α₁₉(3) stabilizes nontrivially
by Theorem 2.5. Thus a lift from S¹⁵ can be adjusted to represent μ
itself. These compositions on S⁵ stay nonzero after every suspension.
In stem 86 = 4·22−2, Gray gives 3-torsion for m < 22. For m ≥ 22,
all higher double suspensions are 3-local isomorphisms by (2.1.8):
in a comparison with j ≥ m+1 the neighboring fiber stems are at most
88−4j < 0. The stable group contains β₆/₂ by the same table.

Ravenel also lists β₁β₆/₃ in stem 92 and β₁²β₅ in stem 94.
For the former, represent β₆/₃ of stem 82 on S⁴³ using 3-primary
stability (84−4j < 0 for j ≥ 22), and compose with β₁ on S³³.
For the latter, take the two β₁ factors on S⁵ and S¹⁵ followed by
β₅ on S²⁵. Both compositions have nonzero stabilization.
https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf

The finite part of H2 uses Toda's tables on printed pages 61, 73 and 74.
Use Proposition 6.3 for the entries common to both possibilities at 76 and
77. The 38-stem in the stated dimension range is stable and has 3-torsion.
At stem 70 the alpha family omitted from the table modulo A supplies the
stated entries by Gray with L = 18. The 69-stem entries on p. 73 include dimensions 11, 13, 15 and
21 through 33 odd. The second stage tests both odd spheres
against these finite data as well as the two infinite families.
-/

namespace OMA.R_mo_377545_R1_H4_R1

open OMA.S_mo_377545

def H1 : Prop :=
  ∀ (m t p : ℕ) (y : Sphere (2*m+1)), 0 < m → p.Prime → 3 < p →
    (∃ a : HomotopyGroup.Pi (2*m+t+1) (Sphere (2*m+1)) y, orderOf a = p) →
    (t+2 < 2*p*(p-1) → ∃ r : ℕ, 0 < r ∧
      (t+1 = 2*(p-1)*r ∨ (t+2 = 2*(p-1)*r ∧ m ≤ r))) ∧
    (p = 5 → 2 ≤ m → t ≤ 79 →
      let D := fun d : ℕ => d = 0 ∨ d%8 = 7 ∨ d = 38 ∨ d = 45 ∨ d = 76
      D t ∨ ∃ j : Fin 11, m < j.val ∧
      ((8*j.val ≤ t+1 ∧ D (t+1-8*j.val)) ∨ (8*j.val ≤ t+2 ∧ D (t+2-8*j.val))))

def H2 : Prop :=
  ∀ (m t L : ℕ) (y : Sphere (2*m+1)), 0 < m → 0 < L →
    (t+1 = 4*L ∨ (t+2 = 4*L ∧ m + padicValNat 3 L < L) ∨
      (2 ≤ m ∧ (t = 84 ∨ t = 85 ∨ t = 86 ∨ (t = 92 ∧ 16 ≤ m) ∨ t = 94 ∨ (t = 38 ∧ 20 ≤ m) ∨ t = 52 ∨ t = 62 ∨ t = 78 ∨ (t = 53 ∧ m ≤ 7) ∨
      (t = 54 ∧ m ≤ 13) ∨ (t = 60 ∧ (m = 2 ∨ m = 3 ∨ (5 ≤ m ∧ m ≤ 7))) ∨
      (t = 61 ∧ m ≤ 12) ∨ (t = 68 ∧ 4 ≤ m) ∨
      (t = 69 ∧ ((5 ≤ m ∧ m ≤ 7) ∨ (10 ≤ m ∧ m ≤ 16))) ∨ (t = 70 ∧ m ≤ 15) ∨ (t = 72 ∧ m = 5) ∨
      (t = 76 ∧ m ≤ 9) ∨ (t = 77 ∧ 3 ≤ m ∧ m ≤ 9)))) →
    ∃ a : HomotopyGroup.Pi (2*m+t+1) (Sphere (2*m+1)) y, orderOf a = 3

-- For odd n the first summand is the original group. For even n use
-- Serre at q. A second summand below the diagonal cannot have q-torsion.
def H3 : Prop :=
  (∀ (n k : ℕ) (x : Sphere n), 6 ≤ n → n ≤ k+1 →
    let m := (n-1)/2
    let s := k+1-n
    ∃ (y : Sphere (2*m+1)) (z : Sphere (2*(n-1)+1)),
      ∀ q : ℕ, q.Prime → q ≠ 2 →
        ((∃ a : HomotopyGroup.Pi (k+1) (Sphere n) x, orderOf a = q) ↔
         (∃ a : HomotopyGroup.Pi (2*m+s+1) (Sphere (2*m+1)) y, orderOf a = q) ∨
         (Even n ∧ n-1 ≤ s ∧ ∃ a : HomotopyGroup.Pi
           (2*(n-1)+(s-(n-1))+1) (Sphere (2*(n-1)+1)) z, orderOf a = q))) ∧
  (∀ (n s : ℕ) (x : Sphere n), ((s = 68 ∧ n = 7) ∨ (s = 69 ∧ (n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10)) ∨ (s = 76 ∧ 15 ≤ n)) →
    2 ∣ Nat.card (HomotopyGroup.Pi (n+s) (Sphere n) x))

def H4 : Prop :=
  ∀ (n k p : ℕ) (x : Sphere n), let s := k+1-n
    6 ≤ n → 92 ≤ s → (s = 92 → n ≤ 32) → s ≠ 94 →
    (s < n-1 → 90 < s) → 4 ≤ s%8 → s%8 ≤ 6 →
    p.Prime → 3 < p → 2*p*(p-1) ≤ s+2 →
    (∀ m t : ℕ, ((m = (n-1)/2 ∧ t = s) ∨
      (Even n ∧ n-1 ≤ s ∧ m = n-1 ∧ t = s-(n-1))) →
      ∀ L : ℕ, 0 < L → t+1 ≠ 4*L ∧ (t+2 = 4*L → L ≤ m + padicValNat 3 L)) →
    ∀ a : HomotopyGroup.Pi (k+1) (Sphere n) x, orderOf a = p →
      Subgroup.zpowers a ≠ ⊤

lemma valuation_bound (L : ℕ) (hL : 0 < L) : 2 * padicValNat 3 L < L := by
  have exponential (v : ℕ) : 2*v+1 ≤ 3^v := by
    induction v with
    | zero => decide
    | succ v ih => rw [pow_succ]; omega
  have hpow : 3 ^ padicValNat 3 L ≤ L := Nat.le_of_dvd hL pow_padicValNat_dvd
  have := exponential (padicValNat 3 L)
  omega

lemma early_three (support : H1) (gray : H2) (m t p : ℕ) (y : Sphere (2*m+1))
    (hm : 0 < m) (hp : p.Prime) (hp3 : 3 < p) (hearly : t+2 < 2*p*(p-1))
    (present : ∃ a : HomotopyGroup.Pi (2*m+t+1) (Sphere (2*m+1)) y, orderOf a = p) :
    ∃ b : HomotopyGroup.Pi (2*m+t+1) (Sphere (2*m+1)) y, orderOf b = 3 := by
  obtain ⟨r, hr, cases⟩ := (support m t p y hm hp hp3 present).1 hearly
  let b := (p-1)/2
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have heq : 2*b = p-1 := by dsimp [b]; omega
  have hb : 2 ≤ b := by omega
  have hl : 2*r ≤ b*r := Nat.mul_le_mul_right r hb
  have hpos : 0 < b*r := by omega
  have factor : 2*(p-1)*r = 4*(b*r) := by rw [← heq]; ring
  apply gray m t (b*r) y hm hpos
  rcases cases with h | ⟨h, hmr⟩
  · exact Or.inl (h.trans factor)
  · have hv := valuation_bound (b*r) hpos
    exact Or.inr (Or.inl ⟨h.trans factor, by omega⟩)

lemma restrictions (gray : H2) (m t : ℕ) (y : Sphere (2*m+1)) (hm : 0 < m)
    (absent : ¬ ∃ a : HomotopyGroup.Pi (2*m+t+1) (Sphere (2*m+1)) y, orderOf a = 3)
    (L : ℕ) (hL : 0 < L) : t+1 ≠ 4*L ∧ (t+2 = 4*L → L ≤ m + padicValNat 3 L) := by
  refine ⟨fun h => absent (gray m t L y hm hL (Or.inl h)), ?_⟩
  intro h
  by_contra! hlt
  exact absent (gray m t L y hm hL (Or.inr (Or.inl ⟨h, hlt⟩)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma finite_stems (support : H1) (gray : H2) (n s : ℕ) (hn : 6 ≤ n)
    (y : Sphere (2*((n-1)/2)+1)) (z : Sphere (2*(n-1)+1))
    (bound : n ≤ s+1)
    (sel : s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨
      s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 76 ∨ s = 77 ∨ s = 78)
    (present : (∃ a : HomotopyGroup.Pi (2*((n-1)/2)+s+1) _ y, orderOf a = 5) ∨
      (Even n ∧ n-1 ≤ s ∧ ∃ a : HomotopyGroup.Pi (2*(n-1)+(s-(n-1))+1) _ z,
        orderOf a = 5))
    (absent : ¬ ((∃ a : HomotopyGroup.Pi (2*((n-1)/2)+s+1) _ y, orderOf a = 3) ∨
      (Even n ∧ n-1 ≤ s ∧ ∃ a : HomotopyGroup.Pi (2*(n-1)+(s-(n-1))+1) _ z,
        orderOf a = 3))) : (s = 68 ∧ n = 7) ∨ (s = 69 ∧ (n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10)) ∨ (s = 76 ∧ 15 ≤ n) := by
  let D := fun d : ℕ => d = 0 ∨ d%8 = 7 ∨ d = 38 ∨ d = 45 ∨ d = 76
  let five := fun m t : ℕ => 38 ≤ t ∧ (D t ∨ ∃ j : Fin 11, m < j.val ∧
      ((8*j.val ≤ t+1 ∧ D (t+1-8*j.val)) ∨ (8*j.val ≤ t+2 ∧ D (t+2-8*j.val))))
  let three := fun m t : ℕ => t%4 = 3 ∨ (2 ≤ m ∧ (t = 84 ∨ t = 85 ∨ t = 86 ∨ (t = 92 ∧ 16 ≤ m) ∨ t = 94 ∨ (t = 38 ∧ 20 ≤ m) ∨ t = 52 ∨ t = 62 ∨ t = 78 ∨ (t = 53 ∧ m ≤ 7) ∨
      (t = 54 ∧ m ≤ 13) ∨ (t = 60 ∧ (m = 2 ∨ m = 3 ∨ (5 ≤ m ∧ m ≤ 7))) ∨
      (t = 61 ∧ m ≤ 12) ∨ (t = 68 ∧ 4 ≤ m) ∨
      (t = 69 ∧ ((5 ≤ m ∧ m ≤ 7) ∨ (10 ≤ m ∧ m ≤ 16))) ∨ (t = 70 ∧ m ≤ 15) ∨ (t = 72 ∧ m = 5) ∨
      (t = 76 ∧ m ≤ 9) ∨ (t = 77 ∧ 3 ≤ m ∧ m ≤ 9)))
  let possible := fun N S : ℕ =>
    let m := (N-1)/2
    let j := N-1
    let t := S-j
    ¬ three m S ∧ (N%2 = 0 → j ≤ S → ¬ three j t) ∧
    (five m S ∨ (N%2 = 0 ∧ j ≤ S ∧ five j t))
  let _ (d : ℕ) : Decidable (D d) := by dsimp only [D]; infer_instance
  let _ (m t : ℕ) : Decidable (five m t) := by dsimp only [five]; infer_instance
  let _ (m t : ℕ) : Decidable (three m t) := by dsimp only [three]; infer_instance
  let _ (N S : ℕ) : Decidable (possible N S) := by dsimp only [possible]; infer_instance
  have certificate : ∀ N : Fin 80, 6 ≤ N.val → N.val ≤ s+1 → possible N.val s →
      (s = 68 ∧ N.val = 7) ∨ (s = 69 ∧ (N.val = 6 ∨ N.val = 7 ∨ N.val = 9 ∨ N.val = 10)) ∨ (s = 76 ∧ 15 ≤ N.val) := by
    rcases sel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hs : s ≤ 79 := by omega
  have hn' : n < 80 := by omega
  apply certificate ⟨n, hn'⟩ hn bound
  change possible n s
  have n3 (m t : ℕ) (u : Sphere (2*m+1)) (hm : 0 < m)
      (h : ¬ ∃ a : HomotopyGroup.Pi (2*m+t+1) _ u, orderOf a = 3) : ¬ three m t := by
    rintro (res | table)
    · exact h (gray m t ((t+1)/4) u hm (by omega) (Or.inl (by omega)))
    · exact h (gray m t 1 u hm (by decide) (Or.inr (Or.inr table)))
  have has5 (m t : ℕ) (u : Sphere (2*m+1)) (hm : 2 ≤ m) (ht : t ≤ 79)
      (h : ∃ a : HomotopyGroup.Pi (2*m+t+1) _ u, orderOf a = 5)
      (h3 : ¬ ∃ a : HomotopyGroup.Pi (2*m+t+1) _ u, orderOf a = 3) : five m t := by
    refine ⟨?_, (support m t 5 u (by omega) (by decide) (by decide) h).2 rfl hm ht⟩
    by_contra! hlt
    exact h3 (early_three support gray m t 5 u (by omega) (by decide) (by decide) (by omega) h)
  have first := fun h => absent (Or.inl h)
  have second := fun ev dim h => absent (Or.inr ⟨ev, dim, h⟩)
  refine ⟨n3 _ _ y (by omega) first, ?_, ?_⟩
  · intro ev dim
    exact n3 _ _ z (by omega) (second (Nat.even_iff.mpr ev) dim)
  · rcases present with h | ⟨ev, dim, h⟩
    · exact Or.inl (has5 _ _ y (by omega) hs h first)
    · exact Or.inr ⟨Nat.even_iff.mp ev, dim, has5 _ _ z (by omega) (by omega) h (second ev dim)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_377545_R1.H4 := by
  intro support gray serre remaining n k p x s hn hs stable hlo hhi hp hp3 a ha hgen
  have hdeg : n ≤ k+1 := by dsimp [s] at hs; omega
  obtain ⟨y, z, split⟩ := serre.1 n k x hn hdeg
  have generates := (Subgroup.zpowers a).eq_top_iff'.mp hgen
  have card := (orderOf_eq_card_of_forall_mem_zpowers generates).symm.trans ha
  have absent : ¬ ∃ b : HomotopyGroup.Pi (k+1) (Sphere n) x, orderOf b = 3 := by
    rintro ⟨b, hb⟩
    have hd := orderOf_dvd_natCard b
    rw [hb, card] at hd
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  have s3 := (split 3 (by decide) (by decide)).mpr.mt absent
  have hm : 0 < (n-1)/2 := by omega
  have hm' : 0 < n-1 := by omega
  have beta : 2*p*(p-1) ≤ s+2 := by
    by_contra! he
    rcases (split p hp (by omega)).mp ⟨a, ha⟩ with h | ⟨ev, dim, h⟩
    · exact s3 (Or.inl (early_three support gray _ _ p y hm hp hp3 he h))
    · have he' : (s-(n-1))+2 < 2*p*(p-1) := by omega
      exact s3 (Or.inr ⟨ev, dim, early_three support gray _ _ p z hm' hp hp3 he' h⟩)
  have small (sel : s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨
      s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 76 ∨ s = 77 ∨ s = 78) : (s = 68 ∧ n = 7) ∨ (s = 69 ∧ (n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10)) ∨ (s = 76 ∧ 15 ≤ n) := by
    have hs' : s ≤ 78 := by omega
    have hp5 : p = 5 := by
      have odd := hp.eq_two_or_odd.resolve_left (by omega)
      by_contra h
      have h7 : 7 ≤ p := by omega
      have h6 : 6 ≤ p-1 := by omega
      have big := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h7) h6
      omega
    rw [hp5] at ha
    exact finite_stems support gray n s hn y z (by by_contra! h; have := stable (by omega); omega)
      sel ((split 5 (by decide) (by decide)).mp ⟨a, ha⟩) s3
  have noTwo (h : (s = 68 ∧ n = 7) ∨ (s = 69 ∧ (n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10)) ∨ (s = 76 ∧ 15 ≤ n)) : False := by
    have d := serre.2 n s x h
    have deg : n+s = k+1 := by dsimp [s]; omega
    rw [deg, card] at d
    have := hp.eq_one_or_self_of_dvd 2 d
    omega
  have h84 : 84 ≤ s := by
    by_contra! h
    exact noTwo (small (by omega))
  have h92 : 92 ≤ s := by
    by_contra! h
    have mid : s = 84 ∨ s = 85 ∨ s = 86 := by omega
    apply s3
    apply Or.inl
    apply gray _ _ 1 y hm (by decide)
    refine Or.inr (Or.inr ⟨by omega, ?_⟩)
    rcases mid with a | b | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
  have nextThree (test : (s = 92 ∧ 33 ≤ n) ∨ s = 94) : False := by
    apply s3
    apply Or.inl
    apply gray _ _ 1 y hm (by decide)
    refine Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr ?_))⟩)
    rcases test with ⟨hs', hn'⟩ | hs'
    · exact Or.inl ⟨hs', by omega⟩
    · exact Or.inr (Or.inl hs')
  apply remaining n k p x hn h92 (fun h => by
    by_contra! large
    exact nextThree (Or.inl ⟨h, by omega⟩)) (fun h => nextThree (Or.inr h))
    stable hlo hhi hp hp3 beta _ a ha hgen
  · intro m t cases L hL
    rcases cases with ⟨rfl, rfl⟩ | ⟨ev, dim, rfl, rfl⟩
    · exact restrictions gray _ _ y hm (fun h => s3 (Or.inl h)) L hL
    · exact restrictions gray _ _ z hm' (fun h => s3 (Or.inr ⟨ev, dim, h⟩)) L hL

/-!
The 2-primary cases in H3 use the unstable Adams spectral sequence.
We use Baer's basis names (sphere dimension, stem, filtration, optional
basis index), Proposition 2.2, Data 2.3–2.4 and Tables 2–4.
https://arxiv.org/html/2609.23984v1
https://github.com/jfbaer/adams-ehp/tree/main/data
https://github.com/jfbaer/adams-ehp/tree/main/charts/data

On S⁷ take x = 7_20_4 and y = 27_48_4_0. Their product is 7_68_8_0.
The 20-stem of S⁷ has three E₂ classes and 2-primary order 2³.
In the 48-stem on S²⁵ and S²⁷ the E₈ charts have nine and eight
classes respectively, equal to their exact order exponents. In filtration
four, the other E₂ basis vector has nonzero d₂ on both spheres. The
surviving line thus has nonzero coefficient on the vector with leading
term (17,13,11,7). Two suspensions carry that vector from S²⁵ to S²⁷
and carry the other vector to the other vector. x times the other vector
is zero. Thus the indicated product is represented by permanent factors,
with the second a suspension on each page as required by Proposition 2.2.

In stem 69 on S⁷ there are no classes below filtration six. In filtration
six the only class is u = 7_54_5 composed with 61_15_1 = E(60_15_1).
The two terms of its d₂ are 7_53_7_2 composed with 60_15_1 and 7_54_5
composed with 61_14_3. Both products are zero in compositions.csv.
No later incoming differential can reach filtration eight. By Leibniz
the product has no outgoing differential, so it survives to homotopy.

On S⁹ and S¹⁰ use instead 9_25_3 composed with 34_44_4 and its
suspension. The two products are 9_69_7_2 and 10_69_7_1. The first
factors have filtration three, unique in that bidegree, and persist by
the exact order exponents 8 and 6 in the 25-stem. The second factors
are suspensions of 31_44_4. In the 44-stem of S³¹, S³⁴ and S³⁵ the
E₈ counts equal the respective exact order exponents 3, 6 and 5.
Suspension carries the unique filtration-four survivor to the indicated
class throughout. Stem 70 has no classes in filtration five or below
on S⁹ or S¹⁰. Hence there is no possible incoming differential. These
two products survive by the same Leibniz rule. These computations stay
within the complete range of Baer's tables, total degree at most 76.

For S⁶ take the product of 6_19_3 and 25_50_6, and suspend it for S⁷.
The 2-primary group in the 19-stem of S⁶ has order 2⁸ by Hardie,
Marcum and Oda, Proposition 7.4, equal to the eight E₈ classes.
The 50-stem of S²⁴ has nine E₈ classes and exact order 2⁹ (Baer,
Table 3). Its unique class in filtration six suspends to 25_50_6.
Under stabilization the two factors map to the unique classes in
bidegrees (19,3) and (50,6), respectively c₁ and C. Both occur in
the classical E∞ chart. Hence these factors, and their suspensions,
are permanent; the second is a suspension as required by Leibniz.
https://www.openstarts.units.it/server/api/core/bitstreams/08d74db0-6896-48cb-9c92-b519c24e1b70/content
https://doi.org/10.5281/zenodo.6987157

To check the product, use the following two *nonzero* entries of
Baer's compositions.csv in the stable range:
  75_19_3 composed with 94_50_6 = 75_69_9_0,
  75_0_1 composed with 75_69_8_0 = 75_69_9_0.
The author's data/README.md specifies that entries beyond the complete
band are correct where present. No omission in that band is used here.
Thus c₁ C is the nonzero element of the image of h₀ in (69,9):
the IWX classical E₂ table identifies that one-dimensional image as
h₀ h₂ G₀. It survives to E₅ and is hit by d₅(p₁). By naturality
neither unstable product can be hit on pages 2, 3 or 4, because its
stable image is still nonzero on E₅. By Leibniz neither product can
support a differential. For r ≥ 5, an incoming differential would
start in stem 70 in filtration 9−r ≤ 4. There are no such classes
on either S⁶ or S⁷ by Data 2.3, wholly within total degree 74.
These products therefore survive even though their stable detection
ends at E₅. Serre finiteness and Adams convergence give even order
for these five integral groups.

In stem 76 the stable E∞ table contains d₁g₂ in filtration eight.
The two factors d₁ and g₂ occur in filtrations four in stems 32 and 44.
On S¹⁵, 15_44_4 (leading term 13,13,11,7) survives: the E₈ count is
three, equal to the exact 2-order exponent in Baer, Table 3. Its
suspensions in E₂ map to the unique stable filtration-four class g₂.
Represent d₁ on S⁵⁹ using Freudenthal. Composing these two maps gives
a class on S¹⁵ whose stabilization is detected by d₁g₂, and every
suspension remains nonzero. This proves the 76-stem input for n ≥ 15.
-/

/-!
For the 68-stem of S⁷ the odd-primary calculation can also be made exact.
At 5 the 68-stem on S⁹ is zero: in the two fibrations (2.1.8), for j ≥ 5
the possible nonnegative source stems 69−8j and 70−8j are
29,21,13,5 and 30,22,14,6. All vanish stably at 5, as does stem 68.
For S⁷ (j = 4) the sources instead have stems 37 and 38. Thus the group
at 5 is a quotient of the cyclic group generated by the stable beta₁.

To see that the quotient survives, take a = alpha₄*(7) in degree 37.
Toda, Theorem 4.2(2) and Proposition 4.5, give H(a) = 4a₁(5) ≠ 0.
By Proposition 2.1 the groups of invariants in degrees 34 and 72 are
the bottom terms π₇ˢ/5 and π₄₅ˢ/5, since the Tor terms in stems 6 and
44 vanish at 5. Both degrees satisfy i < 147. Thus H(a) is a nonzero
multiple of I(alpha₁). Represent beta₁ on S³⁴ by suspension from S³³
using 5-primary stability. Write b for this representative. By (2.1.4)
and (2.1.11), H(a composed with E³b) is the corresponding multiple of
I(alpha₁ beta₁). This is nonzero in degree 72 because alpha₁ beta₁
generates the cyclic 5-primary stable 45-stem (Iwase, Fact 8.7).
https://www2.math.kyushu-u.ac.jp/~iwase/Works/ls-catm10h.pdf

Toda's table on printed p. 73 has zero in the 68-stem on S⁷ at 3.
The excluded alpha families have stems 2 or 3 modulo 4. At every
prime at least 7 the stem is below the first beta stem and is in
neither congruence class of Theorem 2.5. Serre finiteness therefore
gives order 5 times a power of 2. The lemma below takes this order
calculation as its sole input and gives the equivalent 2-primary test.
-/

lemma first_candidate_iff_two (x : Sphere 7)
    (primary : ∃ j : ℕ, Nat.card (HomotopyGroup.Pi 75 (Sphere 7) x) = 2^j * 5) :
    (¬ Nonempty (HomotopyGroup.Pi 75 (Sphere 7) x ≃* Multiplicative (ZMod 5))) ↔
      ∃ a : HomotopyGroup.Pi 75 (Sphere 7) x, orderOf a = 2 := by
  let G := HomotopyGroup.Pi 75 (Sphere 7) x
  obtain ⟨j, card⟩ := primary
  have finite : Nat.card G ≠ 0 := by rw [show Nat.card G = _ from card]; positivity
  let _ : Finite G := Nat.finite_of_card_ne_zero finite
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · intro excluded
    cases j with
    | zero =>
      simp only [pow_zero, one_mul] at card
      obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [card])
      have generates : Subgroup.zpowers a = ⊤ :=
        Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers a).trans (ha.trans card.symm))
      exact (excluded ⟨(zmodMulEquivOfGenerator ((Subgroup.zpowers a).eq_top_iff'.mp generates)
        card).symm⟩).elim
    | succ j =>
      apply exists_prime_orderOf_dvd_card' (G := G) 2
      rw [card, pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rintro ⟨a, ha⟩ ⟨e⟩
    have five := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 5)
    have divides := orderOf_dvd_natCard a
    rw [ha, five] at divides
    omega

end OMA.R_mo_377545_R1_H4_R1
