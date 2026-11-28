import OMAStatements.S_arxiv_2606_30287

/-!
Finite coupling lemmas for Milojević and Sudakov's Conjecture 1.
The colouring argument for reciprocal biases is due to Alon, Emek, Feldman and
Tennenholtz. The fixed-size sampling criterion is from Milojević and Sudakov,
arXiv:2606.30287, proof of Theorem 4. For sorted-vector certificates for
Manickam–Miklós–Singhi inequalities, see Hartke and Stolee, arXiv:1302.3636.
The certificates for the two finite triple counts below are checked in Lean.
-/

namespace WeightedBernoulli

open Finset OMA.S_arxiv_2606_30287

private lemma product_pushforward {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq B] (f : A → B) (d : A → ℝ) (g : (I → B) → ℝ) :
    ∑ y : I → B, (∏ i, ∑ a, if f a = y i then d a else 0) * g y =
      ∑ x : I → A, (∏ i, d (x i)) * g (f ∘ x) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f ∘ x)]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, f (x i) ≠ y i := by
      by_contra! h
      exact hy (funext (fun i => (h i).symm))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
  · simp

/-- When the total is one, independent uniform colours followed by any balanced
test give exactly the Bernoulli probability in the problem. -/
private lemma colouring_law {A : Type*} [Fintype A] (f : A → Bool) (d : A → ℝ)
    (p : ℝ) (hf : ∀ b : Bool, (∑ a, if f a = b then d a else 0) = if b then p else 1-p)
    (m : ℕ) (w : Fin m → ℝ) :
    probAboveMean m w p =
      ∑ x : Fin m → A, (∏ i, d (x i)) *
        (if p ≤ ∑ i, w i * (if f (x i) then 1 else 0) then 1 else 0) := by
  classical
  unfold probAboveMean
  simpa only [hf, Function.comp_apply] using
    product_pushforward (I := Fin m) f d
      (fun y => if p ≤ ∑ i, w i * (if y i then 1 else 0) then 1 else 0)

/-- It suffices to have a finite family of tests on colours. Each test must
accept a fraction p of the colours, and for every allocation of the weights to
colours at least a fraction p of the tests must catch weight at least p. -/
theorem test_family {A T : Type*} [Fintype A] [Fintype T] [Nonempty T]
    (d : A → ℝ) (hd : ∀ a, 0 ≤ d a) (hd₁ : ∑ a, d a = 1)
    (test : T → A → Bool) (p : ℝ)
    (hbal : ∀ t (b : Bool), (∑ a, if test t a = b then d a else 0) = if b then p else 1-p)
    (m : ℕ) (w : Fin m → ℝ)
    (hgood : ∀ x : Fin m → A, (Fintype.card T : ℝ) * p ≤
      ∑ t, (if p ≤ ∑ i, w i * (if test t (x i) then 1 else 0) then (1 : ℝ) else 0)) :
    p ≤ probAboveMean m w p := by
  classical
  have total : (∑ x : Fin m → A, ∏ i, d (x i)) = 1 := by
    rw [← Fintype.prod_sum, hd₁]
    simp
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hgood x) (Finset.prod_nonneg (s := Finset.univ) (fun i _ => hd (x i)))
  simp_rw [Finset.mul_sum] at h
  rw [← Finset.sum_mul, total, one_mul, Finset.sum_comm] at h
  simp_rw [← colouring_law _ _ _ (hbal _) m w] at h
  simpa using (le_of_mul_le_mul_left (by simpa using h) (Nat.cast_pos.mpr (Fintype.card_pos (α := T)) : (0 : ℝ) < Fintype.card T))

private lemma balanced_of_true {A : Type*} [Fintype A] (d : A → ℝ) (f : A → Bool)
    (p : ℝ) (hs : ∑ a, d a = 1) (ht : (∑ a, if f a = true then d a else 0) = p) :
    ∀ b : Bool, (∑ a, if f a = b then d a else 0) = if b then p else 1-p := by
  intro b
  cases b with
  | true => exact ht
  | false =>
    have h : (∑ a, if f a = false then d a else 0) + p = 1 := by
      rw [← ht, ← Finset.sum_add_distrib, ← hs]
      apply Finset.sum_congr rfl
      intro a _
      cases f a <;> simp
    simpa using eq_sub_of_add_eq h

private def bucket {A : Type*} [DecidableEq A] {m : ℕ} (x : Fin m → A)
    (w : Fin m → ℝ) (a : A) : ℝ := ∑ i, if x i = a then w i else 0

private lemma bucket_sum {A : Type*} [DecidableEq A] {m : ℕ} (x : Fin m → A)
    (w : Fin m → ℝ) (s : Finset A) :
    ∑ a ∈ s, bucket x w a = ∑ i, w i * (if x i ∈ s then 1 else 0) := by
  unfold bucket
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, mul_ite]

/-- Every reciprocal integer bias works, including the endpoint 1/3. -/
theorem reciprocal (n : ℕ) (hn : 0 < n) (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    1 / (n : ℝ) ≤ probAboveMean m w (1 / n) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (∑ _ : Fin n, 1 / (n : ℝ)) = 1 := by simp [hn.ne']
  apply test_family (fun _ : Fin n => 1 / (n : ℝ)) (fun _ => by positivity) hd
    (fun t a : Fin n => decide (a = t))
  · intro t
    apply balanced_of_true _ _ _ hd
    simp
  · intro x
    have hs : ∑ t, bucket x w t = 1 := by simpa [hw] using bucket_sum x w univ
    obtain ⟨t, ht⟩ : ∃ t, 1 / (n : ℝ) ≤ bucket x w t := by
      by_contra! contra
      have hlt := Finset.sum_lt_sum_of_nonempty (s := univ) Finset.univ_nonempty (fun a _ => contra a)
      linarith
    simp [bucket, mul_ite, hn.ne'] at ht ⊢
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

/-- Transfer a deterministic inequality on k-element subsets of n colours to
the exact Bernoulli sum, in every dimension.

The unrestricted slice condition can fail inside the conjectured range. For
n = 25t, k = 8t, take three empty buckets and equal weight in the other n-3.
A k-set succeeds exactly when it avoids all three empty buckets. Its success
fraction is at most (17/25)^3 < 8/25. This obstruction concerns the deterministic
slice condition (the Bier–Manickam construction in arXiv:2606.30287). -/
theorem of_slice {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hSlice : ∀ y : Fin n → ℝ, (∑ a, y a) = 1 →
      (n.choose k : ℝ) * (k / (n : ℝ)) ≤
        ∑ s ∈ (univ : Finset (Fin n)).powersetCard k,
          if k / (n : ℝ) ≤ ∑ a ∈ s, y a then (1 : ℝ) else 0)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    k / (n : ℝ) ≤ probAboveMean m w (k / n) := by
  classical
  let tests := (univ : Finset (Fin n)).powersetCard k
  have : Nonempty ↥tests := Finset.Nonempty.to_subtype (Finset.powersetCard_nonempty.mpr (by simpa using hk))
  have hd : (∑ _ : Fin n, 1 / (n : ℝ)) = 1 := by simp [hn.ne']
  apply test_family (fun _ : Fin n => 1 / (n : ℝ)) (fun _ => by positivity) hd
    (fun (s : ↥tests) a => decide (a ∈ s.val))
  · intro s
    apply balanced_of_true _ _ _ hd
    have hsk := (Finset.mem_powersetCard.mp s.property).2
    simp [hsk, div_eq_mul_inv]
  · intro x
    have hs : ∑ a, bucket x w a = 1 := by simpa [hw] using bucket_sum x w univ
    have hb := hSlice (bucket x w) hs
    simp only [Fintype.card_coe, tests, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, decide_eq_true_eq]
    rw [← Finset.sum_coe_sort tests
      (fun s => if k / (n : ℝ) ≤ ∑ a ∈ s, bucket x w a then (1 : ℝ) else 0)] at hb
    simpa only [bucket_sum] using hb

/-- For a fixed slice size the bucket weights can be sorted before counting. -/
theorem of_sorted_slice {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hSlice : ∀ z : Fin n → ℝ, Antitone z → (∑ a, z a) = 1 →
      (n.choose k : ℝ) * (k / (n : ℝ)) ≤
        ∑ s ∈ (univ : Finset (Fin n)).powersetCard k,
          if k / (n : ℝ) ≤ ∑ a ∈ s, z a then (1 : ℝ) else 0)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    k / (n : ℝ) ≤ probAboveMean m w (k / n) := by
  apply of_slice hn hk _ m w hw
  intro y hy
  let e := Tuple.sort (fun i => -y i)
  have he : Antitone (y ∘ e) := fun i j hij => by
    have h := Tuple.monotone_sort (fun i => -y i) hij
    simpa [Function.comp_def, e] using h
  have h := hSlice (y ∘ e) he ((Equiv.sum_comp e y).trans hy)
  apply h.trans_eq
  symm
  let U := (univ : Finset (Fin n)).powersetCard k
  have hU : U.map (Finset.mapEmbedding e.toEmbedding).toEmbedding = U := by
    dsimp [U]
    rw [← Finset.powersetCard_map]
    simp
  conv_lhs => rw [← show U = (univ : Finset (Fin n)).powersetCard k from rfl, ← hU]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s _
  change (if _ ≤ ∑ a ∈ s.map e.toEmbedding, y a then (1 : ℝ) else 0) = _
  rw [Finset.sum_map]
  rfl

private abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

private def tripleSet {n : ℕ} (t : Triple n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

private def tripleSum {n : ℕ} (z : Fin n → ℝ) (t : Triple n) := z t.1 + z t.2.1 + z t.2.2

private def precedes {n : ℕ} (u t : Triple n) : Bool :=
  decide (u.1 ≤ t.1 ∧ u.2.1 ≤ t.2.1 ∧ u.2.2 ≤ t.2.2)

private def triples (n : ℕ) : List (Triple n) := (List.finRange n).flatMap fun a =>
  ((List.finRange n).filter (a < ·)).flatMap fun b =>
    ((List.finRange n).filter (b < ·)).map fun c => (a,b,c)

private def shadow {n : ℕ} (roots : List (Triple n)) : Finset (Finset (Fin n)) :=
  (((triples n).filter fun u => roots.any (precedes u)).map tripleSet).toFinset

private theorem shadow_bound {n count : ℕ} {quota : ℝ} (z : Fin n → ℝ) (hz : Antitone z) (roots : List (Triple n))
    (hroots : ∀ t ∈ roots, quota ≤ tripleSum z t) (hc : count ≤ (shadow roots).card) :
    (count : ℝ) ≤ ∑ s ∈ (univ : Finset (Fin n)).powersetCard 3,
      if quota ≤ ∑ a ∈ s, z a then (1 : ℝ) else 0 := by
  classical
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply hc.trans (Finset.card_le_card _)
  intro s hs
  simp only [shadow, List.mem_toFinset, List.mem_map, List.mem_filter, List.any_eq_true] at hs
  obtain ⟨u, ⟨hu, t, ht, hut⟩, rfl⟩ := hs
  have hab : u.1 < u.2.1 ∧ u.2.1 < u.2.2 := by
    simp only [triples, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hu
    obtain ⟨a, _, b, ⟨_, hab⟩, c, ⟨_, hbc⟩, rfl⟩ := hu
    exact ⟨hab, hbc⟩
  obtain ⟨ha,hb,hc'⟩ := of_decide_eq_true hut
  have hsum := hroots t ht
  have hgood : quota ≤ tripleSum z u :=
    hsum.trans (add_le_add (add_le_add (hz ha) (hz hb)) (hz hc'))
  have hne₁ := hab.1.ne
  have hne₂ := hab.2.ne
  have hne₃ := (hab.1.trans hab.2).ne
  simp [Finset.mem_filter, tripleSet, hne₁, hne₂, hne₃, tripleSum, add_assoc] at hgood ⊢
  exact hgood

/- On eleven colours, at least 45 of the 165 triples carry weight at least 3/11.
For a sorted vector, each successful triple certifies every componentwise
earlier triple. The finite counts below are evaluated in the Lean kernel. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem eleven_triples (z : Fin 11 → ℝ) (hz : Antitone z) (hs : ∑ i, z i = 1) :
    (45 : ℝ) ≤ ∑ s ∈ (univ : Finset (Fin 11)).powersetCard 3,
      if 3 / 11 ≤ ∑ a ∈ s, z a then (1 : ℝ) else 0 := by
  by_contra fail
  have single (a : Triple 11) (hc : 45 ≤ (shadow [a]).card) : tripleSum z a < 3 / 11 := by
    by_contra! ha
    exact fail (shadow_bound z hz [a] (by simpa using ha) hc)
  have pair (a b : Triple 11) (hc : 45 ≤ (shadow [a,b]).card) (ha : 3 / 11 ≤ tripleSum z a) :
      tripleSum z b < 3 / 11 := by
    by_contra! hb
    exact fail (shadow_bound z hz [a,b] (by simp [ha, hb]) hc)
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty] at hs
  change z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + (z 6 + (z 7 + (z 8 + (z 9 + (z 10 + (0))))))))))) = 1 at hs
  have hOrder0 : z 1 ≤ z 0 := hz (by decide : (0 : Fin 11) ≤ 1)
  have hOrder1 : z 2 ≤ z 1 := hz (by decide : (1 : Fin 11) ≤ 2)
  have hOrder2 : z 3 ≤ z 2 := hz (by decide : (2 : Fin 11) ≤ 3)
  have hOrder3 : z 4 ≤ z 3 := hz (by decide : (3 : Fin 11) ≤ 4)
  have hOrder4 : z 5 ≤ z 4 := hz (by decide : (4 : Fin 11) ≤ 5)
  have hOrder5 : z 6 ≤ z 5 := hz (by decide : (5 : Fin 11) ≤ 6)
  have hOrder6 : z 7 ≤ z 6 := hz (by decide : (6 : Fin 11) ≤ 7)
  have hOrder7 : z 8 ≤ z 7 := hz (by decide : (7 : Fin 11) ≤ 8)
  have hOrder8 : z 9 ≤ z 8 := hz (by decide : (8 : Fin 11) ≤ 9)
  have hOrder9 : z 10 ≤ z 9 := hz (by decide : (9 : Fin 11) ≤ 10)
  have h0_9_10 := single (0, 9, 10) (by decide)
  have h2_3_10 := single (2, 3, 10) (by decide)
  have h2_6_7 := single (2, 6, 7) (by decide)
  have h2_4_8 := single (2, 4, 8) (by decide)
  have h1_6_8 := single (1, 6, 8) (by decide)
  have h3_5_7 := single (3, 5, 7) (by decide)
  have h1_4_10 := single (1, 4, 10) (by decide)
  have h1_5_9 := single (1, 5, 9) (by decide)
  by_cases h0_8_10 : 3 / 11 ≤ tripleSum z (0, 8, 10)
  · -- The triple (0, 8, 10) reaches the threshold.
    have h1_2_3 := pair (0, 8, 10) (1, 2, 3) (by decide) h0_8_10
    simp only [tripleSum] at h0_9_10 h2_6_7 h1_6_8 h3_5_7 h1_2_3
    linarith only [hs, hOrder3, hOrder5, hOrder7, h0_9_10, h2_6_7, h1_6_8, h3_5_7, h1_2_3]
  · replace h0_8_10 := lt_of_not_ge h0_8_10
    by_cases h1_4_9 : 3 / 11 ≤ tripleSum z (1, 4, 9)
    · -- The triple (1, 4, 9) reaches the threshold.
      have h0_1_10 := pair (1, 4, 9) (0, 1, 10) (by decide) h1_4_9
      simp only [tripleSum] at h2_6_7 h2_4_8 h3_5_7 h1_5_9 h0_8_10 h0_1_10
      linarith only [hs, hOrder3, hOrder5, hOrder7, hOrder8, h2_6_7, h2_4_8, h3_5_7, h1_5_9, h0_8_10, h0_1_10]
    · replace h1_4_9 := lt_of_not_ge h1_4_9
      by_cases h1_5_8 : 3 / 11 ≤ tripleSum z (1, 5, 8)
      · -- The triple (1, 5, 8) reaches the threshold.
        have h0_6_8 := pair (1, 5, 8) (0, 6, 8) (by decide) h1_5_8
        simp only [tripleSum] at h0_9_10 h2_3_10 h2_6_7 h2_4_8 h3_5_7 h1_4_10 h1_5_9 h1_4_9 h0_6_8
        linarith only [hs, h0_9_10, h2_3_10, h2_6_7, h2_4_8, h3_5_7, h1_4_10, h1_5_9, h1_4_9, h0_6_8]
      · replace h1_5_8 := lt_of_not_ge h1_5_8
        by_cases h2_5_7 : 3 / 11 ≤ tripleSum z (2, 5, 7)
        · -- The triple (2, 5, 7) reaches the threshold.
          have h1_6_7 := pair (2, 5, 7) (1, 6, 7) (by decide) h2_5_7
          have h3_4_6 := pair (2, 5, 7) (3, 4, 6) (by decide) h2_5_7
          have h0_1_9 := pair (2, 5, 7) (0, 1, 9) (by decide) h2_5_7
          simp only [tripleSum] at h0_9_10 h2_3_10 h2_6_7 h2_4_8 h3_5_7 h1_4_10 h1_5_8 h1_6_7 h3_4_6 h0_1_9
          linarith only [hs, h0_9_10, h2_3_10, h2_6_7, h2_4_8, h3_5_7, h1_4_10, h1_5_8, h1_6_7, h3_4_6, h0_1_9]
        · replace h2_5_7 := lt_of_not_ge h2_5_7
          by_cases h0_7_10 : 3 / 11 ≤ tripleSum z (0, 7, 10)
          · -- The triple (0, 7, 10) reaches the threshold.
            have h1_2_5 := pair (0, 7, 10) (1, 2, 5) (by decide) h0_7_10
            simp only [tripleSum] at h0_7_10 h0_9_10 h2_4_8 h3_5_7 h0_8_10 h1_4_9 h1_2_5
            linarith only [hs, hOrder3, hOrder5, h0_7_10, h0_9_10, h2_4_8, h3_5_7, h0_8_10, h1_4_9, h1_2_5]
          · replace h0_7_10 := lt_of_not_ge h0_7_10
            by_cases h2_3_9 : 3 / 11 ≤ tripleSum z (2, 3, 9)
            · -- The triple (2, 3, 9) reaches the threshold.
              have h1_3_10 := pair (2, 3, 9) (1, 3, 10) (by decide) h2_3_9
              have h0_4_9 := pair (2, 3, 9) (0, 4, 9) (by decide) h2_3_9
              simp only [tripleSum] at h2_3_9 h0_9_10 h2_3_10 h2_6_7 h2_4_8 h1_6_8 h3_5_7 h1_5_9 h0_4_9
              linarith only [hs, h2_3_9, h0_9_10, h2_3_10, h2_6_7, h2_4_8, h1_6_8, h3_5_7, h1_5_9, h0_4_9]
            · replace h2_3_9 := lt_of_not_ge h2_3_9
              by_cases h3_4_7 : 3 / 11 ≤ tripleSum z (3, 4, 7)
              · -- The triple (3, 4, 7) reaches the threshold.
                have h4_5_6 := pair (3, 4, 7) (4, 5, 6) (by decide) h3_4_7
                have h1_3_8 := pair (3, 4, 7) (1, 3, 8) (by decide) h3_4_7
                simp only [tripleSum] at h1_6_8 h0_8_10 h1_4_9 h2_5_7 h0_7_10 h2_3_9 h4_5_6 h1_3_8
                linarith only [hs, h1_6_8, h0_8_10, h1_4_9, h2_5_7, h0_7_10, h2_3_9, h4_5_6, h1_3_8]
              · replace h3_4_7 := lt_of_not_ge h3_4_7
                by_cases h0_6_10 : 3 / 11 ≤ tripleSum z (0, 6, 10)
                · -- The triple (0, 6, 10) reaches the threshold.
                  have h1_2_8 := pair (0, 6, 10) (1, 2, 8) (by decide) h0_6_10
                  have h1_4_5 := pair (0, 6, 10) (1, 4, 5) (by decide) h0_6_10
                  simp only [tripleSum] at h0_9_10 h2_6_7 h1_6_8 h3_5_7 h0_7_10 h2_3_9 h3_4_7 h1_4_5
                  linarith only [hs, hOrder7, h0_9_10, h2_6_7, h1_6_8, h3_5_7, h0_7_10, h2_3_9, h3_4_7, h1_4_5]
                · replace h0_6_10 := lt_of_not_ge h0_6_10
                  simp only [tripleSum] at h2_4_8 h1_6_8 h1_5_9 h0_8_10 h2_5_7 h2_3_9 h3_4_7 h0_6_10
                  linarith only [hs, h2_4_8, h1_6_8, h1_5_9, h0_8_10, h2_5_7, h2_3_9, h3_4_7, h0_6_10]

/-- A non-reciprocal bias, valid for arbitrary dimension and real weights of total one. -/
theorem three_elevenths (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    (3 / 11 : ℝ) ≤ probAboveMean m w (3 / 11) := by
  apply of_sorted_slice (n := 11) (k := 3) (by decide) (by decide) _ m w hw
  intro z hz hs
  convert eleven_triples z hz hs using 1 <;> norm_num [Nat.choose]

/- The sorted thirteen-colour slice has at least 66 winning triples out of 286. -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 48000 in
private theorem thirteen_triples (z : Fin 13 → ℝ) (hz : Antitone z) (hs : ∑ i, z i = 1) :
    (66 : ℝ) ≤ ∑ s ∈ (univ : Finset (Fin 13)).powersetCard 3,
      if 3 / 13 ≤ ∑ a ∈ s, z a then (1 : ℝ) else 0 := by
  by_contra fail
  have single (a : Triple 13) (hc : 66 ≤ (shadow [a]).card) : tripleSum z a < 3 / 13 := by
    by_contra! ha
    exact fail (shadow_bound z hz [a] (by simpa using ha) hc)
  have pair (a b : Triple 13) (hc : 66 ≤ (shadow [a,b]).card) (ha : 3 / 13 ≤ tripleSum z a) :
      tripleSum z b < 3 / 13 := by
    by_contra! hb
    exact fail (shadow_bound z hz [a,b] (by simp [ha, hb]) hc)
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty] at hs
  change z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + (z 6 + (z 7 + (z 8 + (z 9 + (z 10 + (z 11 + (z 12 + (0))))))))))))) = 1 at hs
  have hOrder0 : z 1 ≤ z 0 := hz (by decide : (0 : Fin 13) ≤ 1)
  have hOrder1 : z 2 ≤ z 1 := hz (by decide : (1 : Fin 13) ≤ 2)
  have hOrder2 : z 3 ≤ z 2 := hz (by decide : (2 : Fin 13) ≤ 3)
  have hOrder3 : z 4 ≤ z 3 := hz (by decide : (3 : Fin 13) ≤ 4)
  have hOrder4 : z 5 ≤ z 4 := hz (by decide : (4 : Fin 13) ≤ 5)
  have hOrder5 : z 6 ≤ z 5 := hz (by decide : (5 : Fin 13) ≤ 6)
  have hOrder6 : z 7 ≤ z 6 := hz (by decide : (6 : Fin 13) ≤ 7)
  have hOrder7 : z 8 ≤ z 7 := hz (by decide : (7 : Fin 13) ≤ 8)
  have hOrder8 : z 9 ≤ z 8 := hz (by decide : (8 : Fin 13) ≤ 9)
  have hOrder9 : z 10 ≤ z 9 := hz (by decide : (9 : Fin 13) ≤ 10)
  have hOrder10 : z 11 ≤ z 10 := hz (by decide : (10 : Fin 13) ≤ 11)
  have hOrder11 : z 12 ≤ z 11 := hz (by decide : (11 : Fin 13) ≤ 12)
  have h0_11_12 := single (0, 11, 12) (by decide)
  have h2_5_9 := single (2, 5, 9) (by decide)
  have h1_6_10 := single (1, 6, 10) (by decide)
  have h1_5_11 := single (1, 5, 11) (by decide)
  have h3_4_10 := single (3, 4, 10) (by decide)
  have h3_6_8 := single (3, 6, 8) (by decide)
  have h2_4_11 := single (2, 4, 11) (by decide)
  by_cases h0_10_12 : 3 / 13 ≤ tripleSum z (0, 10, 12)
  ·
    have h1_2_3 := pair (0, 10, 12) (1, 2, 3) (by decide) h0_10_12
    simp only [tripleSum] at h0_11_12 h2_5_9 h1_6_10 h3_4_10 h3_6_8 h1_2_3
    linarith only [hs, hOrder3, hOrder4, hOrder6, hOrder8, h0_11_12, h2_5_9, h1_6_10, h3_4_10, h3_6_8, h1_2_3]
  · replace h0_10_12 := lt_of_not_ge h0_10_12
    by_cases h1_4_12 : 3 / 13 ≤ tripleSum z (1, 4, 12)
    ·
      have h0_5_6 := pair (1, 4, 12) (0, 5, 6) (by decide) h1_4_12
      simp only [tripleSum] at h0_11_12 h2_5_9 h1_6_10 h1_5_11 h3_6_8 h2_4_11 h0_10_12 h0_5_6
      linarith only [hs, hOrder3, hOrder6, hOrder7, hOrder8, hOrder11, h0_11_12, h2_5_9, h1_6_10, h1_5_11, h3_6_8, h2_4_11, h0_10_12, h0_5_6]
    · replace h1_4_12 := lt_of_not_ge h1_4_12
      by_cases h4_5_8 : 3 / 13 ≤ tripleSum z (4, 5, 8)
      ·
        have h0_6_7 := pair (4, 5, 8) (0, 6, 7) (by decide) h4_5_8
        simp only [tripleSum] at h4_5_8 h0_11_12 h2_5_9 h1_5_11 h3_4_10 h3_6_8 h0_10_12 h1_4_12 h0_6_7
        linarith only [hs, hOrder3, hOrder6, hOrder7, h4_5_8, h0_11_12, h2_5_9, h1_5_11, h3_4_10, h3_6_8, h0_10_12, h1_4_12, h0_6_7]
      · replace h4_5_8 := lt_of_not_ge h4_5_8
        by_cases h1_8_9 : 3 / 13 ≤ tripleSum z (1, 8, 9)
        ·
          have h0_1_11 := pair (1, 8, 9) (0, 1, 11) (by decide) h1_8_9
          simp only [tripleSum] at h1_8_9 h2_5_9 h1_5_11 h3_4_10 h3_6_8 h2_4_11 h0_10_12 h1_4_12 h4_5_8 h0_1_11
          linarith only [hs, hOrder5, hOrder6, hOrder8, h1_8_9, h2_5_9, h1_5_11, h3_4_10, h3_6_8, h2_4_11, h0_10_12, h1_4_12, h4_5_8, h0_1_11]
        · replace h1_8_9 := lt_of_not_ge h1_8_9
          by_cases h2_7_8 : 3 / 13 ≤ tripleSum z (2, 7, 8)
          ·
            have h3_4_6 := pair (2, 7, 8) (3, 4, 6) (by decide) h2_7_8
            simp only [tripleSum] at h2_5_9 h1_5_11 h3_6_8 h2_4_11 h0_10_12 h4_5_8 h1_8_9 h3_4_6
            linarith only [hs, hOrder5, hOrder6, h2_5_9, h1_5_11, h3_6_8, h2_4_11, h0_10_12, h4_5_8, h1_8_9, h3_4_6]
          · replace h2_7_8 := lt_of_not_ge h2_7_8
            by_cases h2_4_10 : 3 / 13 ≤ tripleSum z (2, 4, 10)
            ·
              have h0_1_12 := pair (2, 4, 10) (0, 1, 12) (by decide) h2_4_10
              simp only [tripleSum] at h0_11_12 h1_6_10 h1_5_11 h3_4_10 h3_6_8 h4_5_8 h2_7_8 h0_1_12
              linarith only [hs, hOrder8, hOrder9, h0_11_12, h1_6_10, h1_5_11, h3_4_10, h3_6_8, h4_5_8, h2_7_8, h0_1_12]
            · replace h2_4_10 := lt_of_not_ge h2_4_10
              by_cases h0_9_12 : 3 / 13 ≤ tripleSum z (0, 9, 12)
              ·
                have h1_2_5 := pair (0, 9, 12) (1, 2, 5) (by decide) h0_9_12
                simp only [tripleSum] at h0_11_12 h1_6_10 h3_6_8 h4_5_8 h2_7_8 h2_4_10 h1_2_5
                linarith only [hs, hOrder6, hOrder8, h0_11_12, h1_6_10, h3_6_8, h4_5_8, h2_7_8, h2_4_10, h1_2_5]
              · replace h0_9_12 := lt_of_not_ge h0_9_12
                by_cases h1_7_9 : 3 / 13 ≤ tripleSum z (1, 7, 9)
                ·
                  have h0_4_10 := pair (1, 7, 9) (0, 4, 10) (by decide) h1_7_9
                  simp only [tripleSum] at h0_11_12 h1_6_10 h1_5_11 h3_4_10 h3_6_8 h4_5_8 h2_7_8 h0_4_10
                  linarith only [hs, hOrder8, hOrder11, h0_11_12, h1_6_10, h1_5_11, h3_4_10, h3_6_8, h4_5_8, h2_7_8, h0_4_10]
                · replace h1_7_9 := lt_of_not_ge h1_7_9
                  by_cases h3_5_8 : 3 / 13 ≤ tripleSum z (3, 5, 8)
                  ·
                    have h3_6_7 := pair (3, 5, 8) (3, 6, 7) (by decide) h3_5_8
                    simp only [tripleSum] at h2_5_9 h1_5_11 h2_4_11 h0_10_12 h4_5_8 h1_8_9 h3_6_7
                    linarith only [hs, h2_5_9, h1_5_11, h2_4_11, h0_10_12, h4_5_8, h1_8_9, h3_6_7]
                  · replace h3_5_8 := lt_of_not_ge h3_5_8
                    by_cases h1_5_10 : 3 / 13 ≤ tripleSum z (1, 5, 10)
                    ·
                      have h0_5_11 := pair (1, 5, 10) (0, 5, 11) (by decide) h1_5_10
                      simp only [tripleSum] at h1_5_10 h2_5_9 h1_6_10 h1_5_11 h3_4_10 h1_4_12 h4_5_8 h0_9_12 h1_7_9 h3_5_8 h0_5_11
                      linarith only [hs, hOrder9, h1_5_10, h2_5_9, h1_6_10, h1_5_11, h3_4_10, h1_4_12, h4_5_8, h0_9_12, h1_7_9, h3_5_8, h0_5_11]
                    · replace h1_5_10 := lt_of_not_ge h1_5_10
                      by_cases h2_6_8 : 3 / 13 ≤ tripleSum z (2, 6, 8)
                      ·
                        have h3_5_7 := pair (2, 6, 8) (3, 5, 7) (by decide) h2_6_8
                        simp only [tripleSum] at h0_11_12 h2_5_9 h1_6_10 h3_6_8 h4_5_8 h2_4_10 h1_7_9 h3_5_7
                        linarith only [hs, h0_11_12, h2_5_9, h1_6_10, h3_6_8, h4_5_8, h2_4_10, h1_7_9, h3_5_7]
                      · replace h2_6_8 := lt_of_not_ge h2_6_8
                        by_cases h0_8_12 : 3 / 13 ≤ tripleSum z (0, 8, 12)
                        ·
                          have h1_2_8 := pair (0, 8, 12) (1, 2, 8) (by decide) h0_8_12
                          have h1_4_5 := pair (0, 8, 12) (1, 4, 5) (by decide) h0_8_12
                          simp only [tripleSum] at h0_8_12 h0_11_12 h3_6_8 h0_10_12 h4_5_8 h2_7_8 h0_9_12 h1_7_9 h1_2_8 h1_4_5
                          linarith only [hs, h0_8_12, h0_11_12, h3_6_8, h0_10_12, h4_5_8, h2_7_8, h0_9_12, h1_7_9, h1_2_8, h1_4_5]
                        · replace h0_8_12 := lt_of_not_ge h0_8_12
                          by_cases h3_4_9 : 3 / 13 ≤ tripleSum z (3, 4, 9)
                          ·
                            have h0_7_8 := pair (3, 4, 9) (0, 7, 8) (by decide) h3_4_9
                            simp only [tripleSum] at h3_4_9 h3_4_10 h3_6_8 h2_4_11 h1_4_12 h4_5_8 h1_7_9 h3_5_8 h0_8_12 h0_7_8
                            linarith only [hs, hOrder8, h3_4_9, h3_4_10, h3_6_8, h2_4_11, h1_4_12, h4_5_8, h1_7_9, h3_5_8, h0_8_12, h0_7_8]
                          · replace h3_4_9 := lt_of_not_ge h3_4_9
                            by_cases h2_3_12 : 3 / 13 ≤ tripleSum z (2, 3, 12)
                            ·
                              have h0_4_12 := pair (2, 3, 12) (0, 4, 12) (by decide) h2_3_12
                              simp only [tripleSum] at h2_3_12 h2_5_9 h3_6_8 h0_9_12 h1_7_9 h2_6_8 h3_4_9 h0_4_12
                              linarith only [hs, hOrder9, hOrder10, hOrder11, h2_3_12, h2_5_9, h3_6_8, h0_9_12, h1_7_9, h2_6_8, h3_4_9, h0_4_12]
                            · replace h2_3_12 := lt_of_not_ge h2_3_12
                              by_cases h1_4_11 : 3 / 13 ≤ tripleSum z (1, 4, 11)
                              ·
                                have h2_3_11 := pair (1, 4, 11) (2, 3, 11) (by decide) h1_4_11
                                have h1_5_9 := pair (1, 4, 11) (1, 5, 9) (by decide) h1_4_11
                                have h2_5_6 := pair (1, 4, 11) (2, 5, 6) (by decide) h1_4_11
                                simp only [tripleSum] at h0_11_12 h2_5_9 h1_6_10 h3_4_10 h3_6_8 h4_5_8 h2_7_8 h1_7_9 h2_5_6
                                linarith only [hs, h0_11_12, h2_5_9, h1_6_10, h3_4_10, h3_6_8, h4_5_8, h2_7_8, h1_7_9, h2_5_6]
                              · replace h1_4_11 := lt_of_not_ge h1_4_11
                                by_cases h1_6_9 : 3 / 13 ≤ tripleSum z (1, 6, 9)
                                ·
                                  have h0_4_11 := pair (1, 6, 9) (0, 4, 11) (by decide) h1_6_9
                                  simp only [tripleSum] at h1_6_9 h1_6_10 h1_5_11 h3_6_8 h1_4_12 h4_5_8 h1_7_9 h2_6_8 h0_8_12 h0_4_11
                                  linarith only [hs, hOrder8, h1_6_9, h1_6_10, h1_5_11, h3_6_8, h1_4_12, h4_5_8, h1_7_9, h2_6_8, h0_8_12, h0_4_11]
                                · replace h1_6_9 := lt_of_not_ge h1_6_9
                                  by_cases h0_7_12 : 3 / 13 ≤ tripleSum z (0, 7, 12)
                                  ·
                                    have h1_2_12 := pair (0, 7, 12) (1, 2, 12) (by decide) h0_7_12
                                    have h1_5_6 := pair (0, 7, 12) (1, 5, 6) (by decide) h0_7_12
                                    simp only [tripleSum] at h0_11_12 h3_4_10 h3_6_8 h4_5_8 h2_7_8 h1_5_10 h1_6_9 h1_5_6
                                    linarith only [hs, hOrder8, h0_11_12, h3_4_10, h3_6_8, h4_5_8, h2_7_8, h1_5_10, h1_6_9, h1_5_6]
                                  · replace h0_7_12 := lt_of_not_ge h0_7_12
                                    simp only [tripleSum] at h2_5_9 h1_6_10 h3_4_10 h3_6_8 h0_10_12 h4_5_8 h2_7_8 h1_7_9 h0_7_12
                                    linarith only [hs, hOrder10, h2_5_9, h1_6_10, h3_4_10, h3_6_8, h0_10_12, h4_5_8, h2_7_8, h1_7_9, h0_7_12]

theorem three_thirteenths (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    (3 / 13 : ℝ) ≤ probAboveMean m w (3 / 13) := by
  apply of_sorted_slice (n := 13) (k := 3) (by decide) (by decide) _ m w hw
  intro z hz hs
  convert thirteen_triples z hz hs using 1 <;> norm_num [Nat.choose]

private def coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r

private def outcomeMass {m : ℕ} (r : ℝ) (x : Fin m → Bool) : ℝ := ∏ i, coin r (x i)

private def selected {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ i, w i * (if x i then 1 else 0)

private def remaining {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (i : Fin m) : ℝ :=
  if x i then 0 else w i

private theorem disjoint_sample (p r : ℝ) (he : (1-r)*p = r) (m : ℕ) (w : Fin m → ℝ) :
    probAboveMean m w r =
      ∑ x : Fin m → Bool, outcomeMass r x * ∑ y : Fin m → Bool, outcomeMass p y *
        (if r ≤ selected (remaining w x) y then 1 else 0) := by
  classical
  let d (a : Bool × Bool) := coin r a.1 * coin p a.2
  let f (a : Bool × Bool) := !a.1 && a.2
  have hd : ∑ a, d a = 1 := by
    simp [Fintype.sum_prod_type, d, coin]
    ring
  rw [colouring_law f d r (balanced_of_true d f r hd (by
    simpa [Fintype.sum_prod_type, f, d, coin] using he)) m w]
  let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change (∏ i, coin r (x i) * coin p (y i)) *
    (if r ≤ ∑ i, w i * (if (!x i && y i) then 1 else 0) then 1 else 0) = _
  rw [Finset.prod_mul_distrib, mul_assoc]
  have h : (∑ i, w i * (if (!x i && y i) then 1 else 0)) = selected (remaining w x) y := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : x i <;> simp [remaining, h]
  rw [h]
  rfl

/-- Reserve each coordinate with bias r=p/(1+p), then sample the remainder
with bias p. The second sample again has bias r independently at every
coordinate. If the reserve misses its quota, the remainder has mass at least
1-r, so the second sample succeeds conditionally with probability at least p. -/
private theorem lift_remainder {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1)
    (good : ∀ x : Fin m → Bool, let v := remaining w x
      let s := ∑ i, v i
      0 < s → p ≤ probAboveMean m (fun i => v i / s) p) :
    p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
  classical
  let r := p / (1+p)
  have hd : 0 < 1+p := by linarith
  have hr : 0 < r := div_pos hp hd
  have hr₁ : r < 1 := (div_lt_one hd).mpr (by linarith)
  have he : (1-r)*p = r := by dsimp [r]; field_simp; ring
  let P := probAboveMean m w r
  let second (x : Fin m → Bool) := ∑ y : Fin m → Bool, outcomeMass p y *
    (if r ≤ selected (remaining w x) y then (1 : ℝ) else 0)
  have nonneg {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (x : Fin m → Bool) : 0 ≤ outcomeMass a x :=
    Finset.prod_nonneg (fun i _ => by unfold coin; split <;> linarith)
  have bound (x : Fin m → Bool) : (if r ≤ selected w x then 0 else p) ≤ second x := by
    split_ifs with hx
    · apply Finset.sum_nonneg
      intro y _
      exact mul_nonneg (nonneg hp.le hp₁ y) (by split <;> norm_num)
    · let v := remaining w x
      let s := ∑ i, v i
      have hs : s + selected w x = 1 := by
        dsimp only [s, selected]
        refine Eq.trans ?_ hw
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases h : x i <;> simp [v, remaining, h]
      have hs₀ : 0 < s := by linarith
      apply (good x hs₀).trans
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (nonneg hp.le hp₁ y)
      have hy : selected (fun i => v i / s) y = selected v y / s := by
        unfold selected
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      change (if p ≤ selected (fun i => v i / s) y then (1 : ℝ) else 0) ≤
        (if r ≤ selected v y then 1 else 0)
      rw [hy]
      by_cases h : p ≤ selected v y / s
      · have h₁ := (le_div_iff₀ hs₀).mp h
        have h₂ := mul_le_mul_of_nonneg_left (show 1-r ≤ s by linarith) hp.le
        have : r ≤ selected v y := by linarith
        simp [h, this]
      · simp only [if_neg h]
        split <;> norm_num
  have mass_one : (∑ x : Fin m → Bool, outcomeMass r x) = 1 := by
    unfold outcomeMass
    rw [← Fintype.prod_sum (fun (_ : Fin m) b => coin r b)]
    simp [coin]
  have split_mass : ∑ x : Fin m → Bool, outcomeMass r x *
      (if r ≤ selected w x then 0 else p) = p * (1-P) := by
    rw [← mass_one]
    dsimp only [P, probAboveMean]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change outcomeMass r x * (if r ≤ selected w x then 0 else p) =
      p * (outcomeMass r x - outcomeMass r x * if r ≤ selected w x then 1 else 0)
    split <;> ring
  have h : p * (1-P) ≤ P := by
    rw [← split_mass]
    change _ ≤ probAboveMean m w r
    rw [disjoint_sample p r he]
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bound x) (nonneg hr.le hr₁.le x))
  apply (div_le_iff₀ hd).mpr
  change p ≤ P * (1+p)
  linarith

/-- A bias valid for every signed weighting of total one gives another such bias. -/
theorem lift_bias {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (good : ∀ (m : ℕ) (w : Fin m → ℝ), ∑ i, w i = 1 → p ≤ probAboveMean m w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
  apply lift_remainder hp hp₁ m w hw
  intro x
  dsimp only
  intro hs
  apply good
  rw [← Finset.sum_div, div_self hs.ne']

/-- The lifting step also preserves validity just for nonnegative weights. -/
theorem lift_nonnegative {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (good : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      p ≤ probAboveMean m w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
  apply lift_remainder hp hp₁ m w hsum
  intro x
  dsimp only
  intro hs
  apply good
  · intro i
    apply div_nonneg _ hs.le
    unfold remaining
    split <;> simp [hw i]
  · rw [← Finset.sum_div, div_self hs.ne']

/-- Infinitely many biases with reduced numerator three. -/
theorem three_over_eleven_add (n m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    (3 : ℝ)/(11+3*n) ≤ probAboveMean m w (3/(11+3*n)) := by
  induction n generalizing m with
  | zero => simpa using three_elevenths m w hw
  | succ n ih =>
    have ha : 0 < (11 : ℝ) + 3*n := by positivity
    have hb : (3 : ℝ)/(11+3*n) ≤ 1 := (div_le_one ha).mpr (by linarith [Nat.cast_nonneg n (α := ℝ)])
    have h := lift_bias (div_pos (by norm_num : (0:ℝ)<3) ha) hb (fun m w hw => ih m w hw) m w hw
    have heq : ((3 : ℝ)/(11+3*n))/(1+3/(11+3*n)) = 3/(11+3*(n+1)) := by
      field_simp
      ring
    simpa only [heq, Nat.cast_succ] using h

/-- Every p=3/k with k≥11, in arbitrary dimension. The two nonzero residue
classes modulo three start with 11 and 13, and lifting adds three. -/
theorem numerator_three {k : ℕ} (hk : 11 ≤ k) (m : ℕ) (w : Fin m → ℝ)
    (hw : ∑ i, w i = 1) : (3 : ℝ)/k ≤ probAboveMean m w (3/k) := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    rcases (show k=11 ∨ k=12 ∨ k=13 ∨ 14≤k by omega) with h | h | h | h
    · subst k
      exact three_elevenths m w hw
    · subst k
      convert reciprocal 4 (by decide) m w hw using 1 <;> norm_num
    · subst k
      exact three_thirteenths m w hw
    · have h₀ : 0 < ((k-3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-3 by omega)
      have h₁ : 3/((k-3 : ℕ) : ℝ) ≤ 1 := (div_le_one h₀).mpr (by exact_mod_cast (show 3 ≤ k-3 by omega))
      have hpos := div_pos (by norm_num : 0 < (3:ℝ)) h₀
      have hpre := lift_bias hpos h₁ (fun n v ht => ih (k-3) (by omega) (by omega) n v ht) m w hw
      have heq : (3/((k-3 : ℕ) : ℝ))/(1+3/((k-3 : ℕ) : ℝ)) = 3/k := by
        have hcast : ((k-3 : ℕ) : ℝ) = k-3 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hcast] at h₀ ⊢
        have K : 0 < (k : ℝ) := by linarith
        field_simp
        ring
      simpa only [heq] using hpre

/-- The remaining non-reciprocal case with numerator three follows from the
published (20,6) slice bound in Hartke and Stolee, Theorem 12 and Table 2,
arXiv:1302.3636. This theorem checks the transfer; its finite counting input
is explicit. Center the twenty bucket weights by subtracting 1/20. -/
theorem three_tenths_of_mms_twenty_six
    (mms : ∀ z : Fin 20 → ℝ, ∑ i, z i = 0 →
      (11628 : ℝ) ≤ ∑ s ∈ (univ : Finset (Fin 20)).powersetCard 6,
        if 0 ≤ ∑ i ∈ s, z i then (1 : ℝ) else 0)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    (3/10 : ℝ) ≤ probAboveMean m w (3/10) := by
  have hs : ∀ y : Fin 20 → ℝ, ∑ i, y i = 1 →
      ((20 : ℕ).choose 6 : ℝ)*(6/20) ≤ ∑ s ∈ (univ : Finset (Fin 20)).powersetCard 6,
        if 6/20 ≤ ∑ i ∈ s, y i then (1 : ℝ) else 0 := by
    intro y hy
    let z (i : Fin 20) := y i - 1/20
    have hz : ∑ i, z i = 0 := by simp [z, Finset.sum_sub_distrib, hy]
    have eq : (∑ s ∈ (univ : Finset (Fin 20)).powersetCard 6,
        if 0 ≤ ∑ i ∈ s, z i then (1 : ℝ) else 0) =
        ∑ s ∈ (univ : Finset (Fin 20)).powersetCard 6,
        if 6/20 ≤ ∑ i ∈ s, y i then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro s h
      have card := (mem_powersetCard.mp h).2
      have same : 0 ≤ ∑ i ∈ s, z i ↔ 6/20 ≤ ∑ i ∈ s, y i := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card, Nat.cast_ofNat]
        constructor <;> intro h <;> linarith
      simp only [same]
    rw [← eq]
    convert mms z hz using 1
    norm_num [Nat.choose]
  convert of_slice (n := 20) (k := 6) (by decide) (by decide) hs m w hw using 1 <;> norm_num

private theorem erase_zero {m : ℕ} (i : Fin (m+1)) (w : Fin (m+1) → ℝ) (hi : w i = 0)
    (p : ℝ) : probAboveMean (m+1) w p = probAboveMean m (fun j => w (i.succAbove j)) p := by
  classical
  unfold probAboveMean
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i), Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply]
  conv_lhs =>
    enter [2,b,2,x]
    rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hi, zero_mul, zero_add,
      mul_assoc]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← Finset.mul_sum]
  ring

private theorem allow_zero (p : ℝ)
    (h : ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      p ≤ probAboveMean m w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    p ≤ probAboveMean m w p := by
  induction m with
  | zero => simp at hsum
  | succ m ih =>
    by_cases pos : ∀ i, 0 < w i
    · exact h _ w (by omega) pos hsum
    · push Not at pos
      obtain ⟨i, hi⟩ := pos
      have hzero := le_antisymm hi (hw i)
      rw [erase_zero i w hzero]
      apply ih _ (fun j => hw (i.succAbove j))
      simpa only [Fin.sum_univ_succAbove w i, hzero, zero_add] using hsum

/-- The entire open interval below 1/4 follows from the single strip
1/4 < p ≤ 1/3. Writing 1/p = n+a with 3 ≤ a < 4 gives the starting bias
1/a. Each lifting step adds exactly one to the reciprocal bias. -/
theorem upper_strip_iff :
    (∀ p : ℝ, 1/4 < p → p ≤ 1/3 →
        ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
          p ≤ probAboveMean m w p) ↔ (type_of% @OMA.S_arxiv_2606_30287.main) := by
  constructor
  · intro strip p hp hp₃ m w hm hw hsum
    rcases eq_or_lt_of_le hp with he | hp
    · subst p
      unfold probAboveMean
      apply Finset.sum_nonneg
      intro v _
      exact mul_nonneg (Finset.prod_nonneg (fun i _ => by split <;> norm_num))
        (by split <;> norm_num)
    have hrec : 3 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
    let n := ⌊1/p-3⌋₊
    let a := 1/p-(n : ℝ)
    have ha : 3 ≤ a := by
      have h : (n : ℝ) ≤ 1/p-3 := Nat.floor_le (by linarith)
      dsimp [a]; linarith
    have ha' : a < 4 := by
      have h : 1/p-3 < (n : ℝ)+1 := Nat.lt_floor_add_one _
      dsimp [a]; linarith
    have ha₀ : 0 < a := by linarith
    have iter (j : ℕ) : ∀ (m : ℕ) (u : Fin m → ℝ), (∀ i, 0 ≤ u i) → ∑ i, u i = 1 →
        1/(a+j) ≤ probAboveMean m u (1/(a+j)) := by
      induction j with
      | zero =>
        simpa only [Nat.cast_zero, add_zero] using
          allow_zero (1/a) (strip (1/a) ((div_lt_div_iff₀ (by norm_num : (0:ℝ)<4) ha₀).mpr (by linarith))
            ((one_div_le_one_div_of_le (by norm_num) ha)))
      | succ j ih =>
        intro m u hu hs
        have hd : 0 < a+j := by positivity
        have h₁ : 1/(a+(j:ℝ)) ≤ 1 := (div_le_one hd).mpr (by linarith [Nat.cast_nonneg j (α := ℝ)])
        have hh := lift_nonnegative (one_div_pos.mpr hd) h₁ ih m u hu hs
        have eq : (1/(a+(j:ℝ)))/(1+1/(a+j)) = 1/(a+(j+1)) := by
          field_simp
          ring
        simpa only [Nat.cast_succ, eq] using hh
    have he : 1/(a+(n:ℝ)) = p := by simp [a]
    simpa only [he] using iter n m w (fun i => (hw i).le) hsum
  · intro full p hp
    exact full p (by linarith)

end WeightedBernoulli

namespace WeightedBernoulli.Threshold

open Finset OMA.S_arxiv_2606_30287

noncomputable def average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x, (∏ i, if x i then p else 1-p) * f x

private theorem split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
    average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
      p * average p (fun x => f (Fin.cons true x)) := by
  unfold average
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_bool, Finset.mul_sum, mul_assoc]
  simp only [Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

private theorem average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
    (Finset.prod_nonneg (fun i _ => by split <;> linarith))

private theorem average_const {m : ℕ} (p c : ℝ) :
    average p (fun _ : Fin m → Bool => c) = c := by
  unfold average
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
  simp

noncomputable def eventProb {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) : ℝ :=
  average p (fun x => if f x then 1 else 0)

private theorem event_bounds {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : (Fin m → Bool) → Bool) : eventProb p f ∈ Set.Icc 0 1 := by
  constructor
  · rw [← average_const (m := m) p 0]
    exact average_mono hp hp' fun x => by split <;> norm_num
  · rw [← average_const (m := m) p 1]
    exact average_mono hp hp' fun x => by split <;> norm_num

noncomputable def boost (c x : ℝ) := (1+c)*x/(1+c*x)

private theorem boost_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    boost c a ≤ boost c b := by
  have hb := ha.trans hab
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (show 0 ≤ 1+c by linarith) (sub_nonneg.mpr hab)]

private theorem boost_mix {p q c a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : p ≤ q)
    (hc : 0 ≤ c) (hrel : q-p = c*p*(1-q)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    boost c ((1-p)*a+p*b) ≤ (1-q)*boost c a+q*boost c b := by
  let x := (1-p)*a+p*b
  have hb₀ := ha.trans hab
  have hx : 0 ≤ x := add_nonneg (mul_nonneg (sub_nonneg.mpr hp') ha) (mul_nonneg hp hb₀)
  have hqp := sub_nonneg.mpr hq
  have hqb := hp.trans hq
  have hp1 := sub_nonneg.mpr hp'
  have hb1 := sub_nonneg.mpr hb
  have hcross : 0 ≤ q*(1+c*x)-p*(1+c*b) := by
    calc 0 ≤ (q-p)*(1-b) + c*q*(1-p)*a := by positivity
         _ = q*(1+c*x)-p*(1+c*b) := by dsimp [x]; linear_combination -b*hrel
  have da : 0 < 1+c*a := by positivity
  have db : 0 < 1+c*b := by positivity
  have dx : 0 < 1+c*x := by positivity
  apply sub_nonneg.mp
  change 0 ≤ (1-q)*boost c a+q*boost c b-boost c x
  calc 0 ≤ (1+c)*(b-a)*(q*(1+c*x)-p*(1+c*b))/((1+c*a)*(1+c*b)*(1+c*x)) := by positivity
       _ = _ := by
         unfold boost
         field_simp
         dsimp [x]
         ring

/-- Bias comparison for increasing Boolean events. If q-p=c*p*(1-q), the
odds at q are at least (1+c) times the odds at p. This form includes events
of probability zero or one. -/
theorem bias_comparison {p q c : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hc : 0 ≤ c) (hrel : q-p = c*p*(1-q)) (m : ℕ) (f : (Fin m → Bool) → Bool)
    (hf : Monotone f) : boost c (eventProb p f) ≤ eventProb q f := by
  induction m with
  | zero =>
    have h0 (r : ℝ) : eventProb r f = (if f default then 1 else 0) := by
      calc eventProb r f = average r (fun _ : Fin 0 → Bool => if f default then 1 else 0) := by
             unfold eventProb
             congr 1
             funext x
             rw [Subsingleton.elim x (default : Fin 0 → Bool)]
           _ = _ := average_const _ _
    simp only [h0]
    cases f default <;> simp [boost, (show (1+c) ≠ 0 by positivity)]
  | succ m ih =>
    let f₀ (x : Fin m → Bool) := f (Fin.cons false x)
    let f₁ (x : Fin m → Bool) := f (Fin.cons true x)
    have hcons {b b' : Bool} {x x' : Fin m → Bool} (h₁ : b ≤ b') (h₂ : x ≤ x') :
        Fin.cons (α := fun _ : Fin (m+1) => Bool) b x ≤ Fin.cons b' x' :=
      (Fin.consOrderIso (fun _ : Fin (m+1) => Bool)).monotone (show (b,x) ≤ (b',x') from ⟨h₁,h₂⟩)
    have h₀ := ih f₀ (fun _ _ h => hf (hcons le_rfl h))
    have h₁ := ih f₁ (fun _ _ h => hf (hcons le_rfl h))
    have hab : eventProb p f₀ ≤ eventProb p f₁ := by
      apply average_mono hp (hpq.trans hq)
      intro x
      have h : f₀ x ≤ f₁ x := hf (hcons (by decide : false ≤ true) (le_refl x))
      cases h0 : f₀ x <;> cases h1 : f₁ x <;> simp_all
      exact False.elim ((by decide : ¬true ≤ false) h)
    have hsplit (r : ℝ) : eventProb r f = (1-r)*eventProb r f₀ + r*eventProb r f₁ :=
      split_average r _
    rw [hsplit, hsplit]
    apply (boost_mix hp (hpq.trans hq) hpq hc hrel (event_bounds hp (hpq.trans hq) f₀).1
      hab (event_bounds hp (hpq.trans hq) f₁).2).trans
    exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left h₁ (hp.trans hpq))

/-- Once the measure of a fixed increasing event reaches the bias, it stays
above the bias as the latter increases inside the open unit interval. -/
theorem propagate {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : Monotone f) (h : p ≤ eventProb p f) :
    q ≤ eventProb q f := by
  let c := (q-p)/(p*(1-q))
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hpq) (by positivity)
  have hrel : q-p = c*p*(1-q) := by dsimp [c]; field_simp [sub_ne_zero.mpr hq.ne']
  have hfix : boost c p = q := by
    unfold boost
    apply (div_eq_iff (by positivity : 1+c*p ≠ 0)).mpr
    linarith
  exact hfix.ge.trans ((boost_mono hc hp.le h).trans (bias_comparison hp.le hpq hq.le hc hrel m f hf))

private lemma avg_add {m : ℕ} (p : ℝ) (f g : (Fin m → Bool) → ℝ) :
    average p (fun x => f x + g x) = average p f + average p g := by
  simp [average, mul_add, Finset.sum_add_distrib]

private lemma avg_scale {m : ℕ} (p a : ℝ) (f : (Fin m → Bool) → ℝ) :
    average p (fun x => a * f x) = a * average p f := by
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private lemma avg_ext {m : ℕ} (p : ℝ) {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x = g x) :
    average p f = average p g := congrArg (average p) (funext h)

private lemma square_shift {m : ℕ} (p a : ℝ) (f : (Fin m → Bool) → ℝ) (h : average p f = 0) :
    average p (fun x => (a+f x)^2) = a^2 + average p (fun x => (f x)^2) := by
  calc _ = average p (fun x => a^2 + (2*a*f x + (f x)^2)) := avg_ext _ (fun _ => by ring)
       _ = _ := by rw [avg_add, average_const, avg_add, avg_scale, h]; ring

private def load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

private def centered {m : ℕ} (w : Fin m → ℝ) (p : ℝ) (x : Fin m → Bool) := load w x - p*(∑ i, w i)

private lemma center_cons {m : ℕ} (w : Fin (m+1) → ℝ) (p : ℝ) (b : Bool) (x : Fin m → Bool) :
    centered w p (Fin.cons b x) = ((if b then w 0 else 0)-p*w 0) +
      centered (fun i => w i.succ) p x := by
  simp only [centered, load, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private theorem moments (m : ℕ) (w : Fin m → ℝ) (p : ℝ) :
    average p (centered w p) = 0 ∧
      average p (fun x => (centered w p x)^2) = p*(1-p)*∑ i, (w i)^2 := by
  induction m with
  | zero => simp [centered, load, average]
  | succ m ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i => w i.succ)
    constructor
    · rw [split_average]
      simp only [center_cons, Bool.false_eq_true, if_false, if_true, avg_add, average_const, h₁]
      ring
    · rw [split_average]
      simp only [center_cons, Bool.false_eq_true, if_false, if_true, square_shift _ _ _ h₁, h₂]
      rw [Fin.sum_univ_succ]
      ring

/-- Two one-sided second-moment bounds at different thresholds. -/
private lemma paired_strict_tails {m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (y : (Fin m → Bool) → ℝ) (hmean : average p y = 0) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (hvar : average p (fun x => (y x)^2) ≤ u*v) :
    1 ≤ average p (fun x => if -u < y x then 1 else 0) +
      average p (fun x => if -v < y x then 1 else 0) := by
  have tail (d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) (hsum : 0 < d+t)
      (hdt : average p (fun x => (y x)^2) ≤ d*t) :
      d/(d+t) ≤ average p (fun x => if -d < y x then (1:ℝ) else 0) := by
    let G (x : Fin m → Bool) : ℝ := if -d < y x then 1 else 0
    have point (x) : (d+t)^2 * (1-G x) ≤ (-t+y x)^2 := by
      by_cases h : -d < y x
      · simp [G, h, sq_nonneg]
      · simp only [G, if_neg h, sub_zero, mul_one]
        nlinarith [mul_nonneg (show 0 ≤ -d-y x by linarith) (show 0 ≤ d+2*t-y x by linarith)]
    have he : average p (fun x => 1-G x) = 1-average p G := by
      change average p (fun x => 1 + -(G x)) = _
      calc _ = average p (fun x => 1 + (-1)*G x) := avg_ext _ (fun _ => by ring)
           _ = _ := by rw [avg_add, average_const, avg_scale]; ring
    have hh := average_mono hp hp' point
    rw [avg_scale, he, square_shift _ _ _ hmean] at hh
    apply (div_le_iff₀ hsum).mpr
    change d ≤ average p G * (d+t)
    apply le_of_mul_le_mul_right _ hsum
    nlinarith only [hh, hdt]
  have h₁ := tail u v hu hv hs hvar
  have h₂ := tail v u hv hu (by rwa [add_comm]) (by simpa [mul_comm] using hvar)
  have hsum : u/(u+v)+v/(v+u) = 1 := by rw [add_comm v u, ← add_div, div_self hs.ne']
  exact hsum.ge.trans (add_le_add h₁ h₂)

private lemma paired_tails {m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (y : (Fin m → Bool) → ℝ) (hmean : average p y = 0) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (hvar : average p (fun x => (y x)^2) ≤ u*v) :
    1 ≤ average p (fun x => if -u ≤ y x then 1 else 0) +
      average p (fun x => if -v ≤ y x then 1 else 0) := by
  have h := paired_strict_tails p hp hp' y hmean u v hu hv hs hvar
  apply h.trans
  apply add_le_add <;> apply average_mono hp hp' <;> intro x <;> split_ifs <;> norm_num <;> linarith

/-- When a pair can reach the quota, the tail variance gives an explicit
sufficient condition for the full Bernoulli lower bound. Arbitrarily many
tail coordinates are allowed. The distinguished weights are listed first. -/
theorem winning_pair_of_second_moment {m : ℕ} (a b p : ℝ) (w : Fin m → ℝ)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1/3) (hw : ∀ i, 0 ≤ w i)
    (htotal : a+b+(∑ i, w i) = 1) (hpair : p ≤ a+b)
    (hab : 0 < a+b)
    (hspread : p*(1-p)*((a+b)^2+∑ i, (w i)^2) ≤ a*b) :
    p ≤ probAboveMean (m+2) (Fin.cons a (Fin.cons b w)) p := by
  classical
  let Q (t : ℝ) : ℝ := average p (fun x => if t ≤ load w x then 1 else 0)
  have hp' : p ≤ 1 := by linarith
  obtain ⟨hmean,hvar⟩ := moments m w p
  have hs : 0 < (a-p*(a+b))+(b-p*(a+b)) := by
    nlinarith only [mul_pos (show 0 < 1-2*p by linarith) hab]
  have hvs : 0 ≤ p*(1-p)*∑ i, (w i)^2 := (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  have hprod : 0 ≤ (a-p*(a+b))*(b-p*(a+b)) := by nlinarith only [hvs,hspread]
  have ha : 0 ≤ a-p*(a+b) := by
    by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hn (by linarith))
  have hb : 0 ≤ b-p*(a+b) := by
    by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (by linarith) hn)
  have hh := paired_tails p hp hp' (centered w p) hmean (a-p*(a+b)) (b-p*(a+b)) ha hb hs
    (by rw [hvar]; nlinarith only [hspread])
  have eq_tail (c : ℝ) : average p (fun x => if -(c-p*(a+b)) ≤ centered w p x then 1 else 0) =
      Q (p-c) := by
    apply avg_ext
    intro x
    have heq : -(c-p*(a+b)) ≤ centered w p x ↔ p-c ≤ load w x := by
      unfold centered
      rw [show (∑ i, w i) = 1-(a+b) by linarith]
      constructor <;> intro h <;> linarith
    simp only [heq]
  rw [eq_tail, eq_tail] at hh
  have split_load {n : ℕ} (a : ℝ) (z : Fin n → ℝ) (v : Bool) (x : Fin n → Bool) :
      load (Fin.cons a z) (Fin.cons v x) = (if v then a else 0)+load z x := by
    simp [load, Fin.sum_univ_succ]
  have decomp : probAboveMean (m+2) (Fin.cons a (Fin.cons b w)) p =
      (1-p)*((1-p)*Q p+p*Q (p-b)) + p*((1-p)*Q (p-a)+p*1) := by
    let w' : Fin (m+2) → ℝ := Fin.cons a (Fin.cons b w)
    change average p (fun x => if p ≤ ∑ i, w' i * (if x i then 1 else 0) then 1 else 0) = _
    simp only [mul_ite, mul_one, mul_zero]
    change average p (fun x => if p ≤ load (Fin.cons a (Fin.cons b w)) x then 1 else 0) = _
    rw [split_average, split_average, split_average (m := m)]
    simp only [split_load, Bool.false_eq_true, if_false, if_true, zero_add]
    have full (x : Fin m → Bool) : p ≤ a+(b+load w x) := by
      have hx : 0 ≤ load w x := Finset.sum_nonneg (fun i _ => by split <;> simp [hw i])
      linarith
    have cut (t l : ℝ) : p ≤ t+l ↔ p-t ≤ l := by constructor <;> intro h <;> linarith
    simp only [full, if_true, cut, average_const, Q, mul_one]
  rw [decomp]
  have nonneg : 0 ≤ Q p := by
    rw [← average_const (m := m) p 0]
    apply average_mono hp hp'
    intro x
    split <;> norm_num
  nlinarith only [mul_nonneg (sq_nonneg (1-p)) nonneg,
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (sub_nonneg.mpr hh)]

private lemma load_monotone {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Monotone (load w) := by
  intro x y h
  apply Finset.sum_le_sum
  intro i _
  have hi := h i
  cases hx : x i <;> cases hy : y i <;> simp_all
  exact False.elim ((by decide : ¬true ≤ false) hi)

/-- The packing test: if every colouring into four classes has a class
reaching the quota p, the Bernoulli inequality holds throughout the upper
strip at that p. -/
theorem forced_colour {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ℝ)
    (hp : 1/4 ≤ p) (hp' : p < 1)
    (h : ∀ x : Fin m → Fin 4, ∃ c : Fin 4, p ≤ ∑ i, if x i = c then w i else 0) :
    p ≤ probAboveMean m w p := by
  classical
  let f (v : Fin m → Bool) := decide (p ≤ load w v)
  have hf : Monotone f := by
    intro x y hxy
    by_cases hwin : p ≤ load w x
    · simp [f, hwin, hwin.trans (load_monotone w hw hxy)]
    · simp [f, hwin]
  have scalePos : 0 < (1/4 : ℝ)/p := by apply div_pos (by norm_num) (by linarith)
  let z (i : Fin m) := ((1/4 : ℝ)/p)*w i
  have scale (v : Fin m → Bool) :
      (1/4 : ℝ) ≤ ∑ i, z i * (if v i then 1 else 0) ↔ p ≤ load w v := by
    have eq : (∑ i, z i * (if v i then 1 else 0)) = ((1/4 : ℝ)/p)*load w v := by
      unfold load
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases v i <;> simp [z]
    rw [eq, ← mul_le_mul_iff_right₀ scalePos]
    field_simp [show p ≠ 0 by linarith] 
  have base : (1/4 : ℝ) ≤ probAboveMean m z (1/4) := by
    have hd : (∑ _ : Fin 4, (1/4 : ℝ)) = 1 := by norm_num
    apply test_family (fun _ : Fin 4 => (1/4 : ℝ)) (fun _ => by norm_num) hd
      (fun t a : Fin 4 => decide (a = t))
    · intro t
      apply balanced_of_true _ _ _ hd
      simp
    · intro x
      obtain ⟨t, ht⟩ := h x
      have won : (1/4 : ℝ) ≤ ∑ i, z i * (if decide (x i = t) then 1 else 0) :=
        (scale _).mpr (by simpa [load] using ht)
      have term := Finset.single_le_sum (f := fun c : Fin 4 =>
        if (1/4 : ℝ) ≤ ∑ i, z i * (if decide (x i = c) then 1 else 0) then (1:ℝ) else 0)
        (fun c _ => by split <;> norm_num) (Finset.mem_univ t)
      rw [if_pos won] at term
      rw [show (Fintype.card (Fin 4) : ℝ)*(1/4) = 1 by norm_num]
      exact term
  have eql : probAboveMean m z (1/4) = eventProb (1/4) f := by
    unfold probAboveMean eventProb average
    apply Finset.sum_congr rfl
    intro v _
    simp only [scale, f, decide_eq_true_eq]
  have eqp : probAboveMean m w p = eventProb p f := by
    unfold probAboveMean eventProb average
    apply Finset.sum_congr rfl
    intro v _
    have hs : (∑ i, w i * (if v i then 1 else 0)) = load w v := by simp [load, mul_ite]
    rw [hs]
    by_cases hc : p ≤ load w v <;> simp [f, hc]
  rw [eqp]
  exact propagate (by norm_num) hp hp' f hf (base.trans_eq eql)

/-- To prove the full statement it suffices to treat the upper strip and
weights admitting a partition into four classes of weight strictly below p. -/
theorem four_class_reduction :
    (∀ (p : ℝ), 1/4 < p → p < 1/3 →
      ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
        (∃ x : Fin m → Fin 4, ∀ c : Fin 4, (∑ i, if x i = c then w i else 0) < p) →
          p ≤ probAboveMean m w p) ↔ (type_of% @OMA.S_arxiv_2606_30287.main) := by
  constructor
  · intro packed
    apply upper_strip_iff.mp
    intro p hp hthird m w hm hw hsum
    rcases hthird.eq_or_lt with h | h
    · subst p
      simpa using reciprocal 3 (by decide) m w hsum
    by_cases small : ∃ x : Fin m → Fin 4, ∀ c : Fin 4, (∑ i, if x i = c then w i else 0) < p
    · exact packed p hp h m w hm hw hsum small
    · push Not at small
      exact forced_colour w (fun i => (hw i).le) p hp.le (by linarith) small
  · intro full p hp hp' m w hm hw hsum _
    exact full p (by linarith) hp'.le m w hm hw hsum

private theorem three_tail_cuts {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a b c d p : ℝ) (hs : ∑ i, w i = d) (ht : a+b+c+d = 1)
    (hp : 0 ≤ p) (hp' : p < 1/3) :
    1-(∑ i, min (w i) (1-3*p)) ≤ average p (fun x => if p-a ≤ load w x then 1 else 0) +
      average p (fun x => if p-b ≤ load w x then 1 else 0) +
      average p (fun x => if p-c ≤ load w x then 1 else 0) := by
  classical
  let r := 1-3*p
  have hr : 0 < r := by dsimp [r]; linarith
  let D (i : Fin 4) : ℝ := if i=3 then r else p
  have hd : ∑ i, D i = 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    change p+(p+(p+(r+0))) = 1
    dsimp [r]; ring
  have hD (i : Fin 4) : 0 ≤ D i := by
    dsimp [D]; split <;> linarith
  let mass (x : Fin m → Fin 4) : ℝ := ∏ i, D (x i)
  have mass0 (x) : 0 ≤ mass x := Finset.prod_nonneg (fun i _ => hD (x i))
  have total : ∑ x, mass x = 1 := by
    dsimp [mass]; rw [← Fintype.prod_sum, hd]; simp
  have marginal (v : Fin m → ℝ) (j : Fin 4) (f : ℝ → ℝ) :
      (∑ x, mass x * f (bucket x v j)) = average (D j) (fun x => f (load v x)) := by
    let test (i : Fin 4) := decide (i=j)
    have bal := balanced_of_true D test (D j) hd (by simp [test])
    have eq := product_pushforward (I := Fin m) test D (fun x => f (load v x))
    simpa [average, bal, bucket, load, test, Function.comp_def, mass] using eq.symm
  let z (i : Fin m) := min (w i) r
  let e := ∑ i, z i
  have hz (i) : 0 ≤ z i := le_min (hw i) hr.le
  have mean : average r (load z) = r*e := by
    have hh := (moments m z r).1
    calc average r (load z) = average r (fun x => centered z r x + r*e) := by
           apply avg_ext
           intro x
           simp [centered, e]
         _ = _ := by rw [avg_add, hh, average_const, zero_add]
  let I (t z : ℝ) : ℝ := if t ≤ z then 1 else 0
  have point (x : Fin m → Fin 4) :
      1 ≤ I (p-a) (bucket x w 0) + I (p-b) (bucket x w 1) +
        I (p-c) (bucket x w 2) + (1/r) * bucket x z 3 := by
    have h₄ : 0 ≤ (1/r) * bucket x z 3 := mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun i _ => by split <;> simp [hz i]))
    have sumfour : bucket x w 0 + bucket x w 1 + bucket x w 2 + bucket x w 3 = d := by
      have hh := bucket_sum x w univ
      simpa [Fin.sum_univ_succ, hs, add_assoc] using hh
    by_cases A : p-a ≤ bucket x w 0 <;> by_cases B : p-b ≤ bucket x w 1 <;>
      by_cases C : p-c ≤ bucket x w 2 <;> simp only [I, A,B,C, if_true, if_false, zero_add, add_zero] <;> try linarith only [h₄]
    have hlast : r ≤ bucket x w 3 := by dsimp [r]; linarith
    have capped : r ≤ bucket x z 3 := by
      by_cases big : ∃ i, x i = 3 ∧ r ≤ w i
      · obtain ⟨i, hi, hi'⟩ := big
        have h := Finset.single_le_sum (f := fun j => if x j = 3 then z j else 0)
          (fun j _ => by split <;> simp [hz j]) (Finset.mem_univ i)
        change r ≤ ∑ j, if x j = 3 then z j else 0
        rw [if_pos hi, show z i = r from min_eq_right hi'] at h
        exact h
      · have same : bucket x z 3 = bucket x w 3 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : x i=3
          · have hi' : w i ≤ r := le_of_not_ge (fun H => big ⟨i,hi,H⟩)
            simp [hi, z, min_eq_left hi']
          · simp [hi]
        rwa [same]
    simpa [hr.ne'] using (mul_le_mul_of_nonneg_left capped (show 0 ≤ 1/r by positivity))
  have sm := Finset.sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (point x) (mass0 x)
  simp only [mul_one, total, mul_add, Finset.sum_add_distrib] at sm
  have fourth : (∑ x, mass x * (1/r * bucket x z 3)) = e := by
    calc _ = (1/r) * ∑ x, mass x * bucket x z 3 := by
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro x _
           ring
         _ = _ := by
           have h := marginal z 3 id
           simp only [id_eq] at h
           rw [h]
           change (1/r)* average r (load z) = e
           rw [mean]
           field_simp
  rw [fourth, marginal w 0 (I (p-a)), marginal w 1 (I (p-b)), marginal w 2 (I (p-c))] at sm
  change 1 ≤ average p _ + average p _ + average p _ + e at sm
  exact (sub_le_iff_le_add).mpr sm

/-- Three distinguished weights, any pair of which reaches the quota. After capping every
remaining weight at 1-3p, if their sum e satisfies (1-p)e ≤ p, the desired inequality follows
in every dimension. The proof assigns the tail four colours of probabilities
p, p, p and 1-3p and bounds the expected weight in the last colour. -/
theorem winning_triple_of_capped_remainder {m : ℕ} (a b c p : ℝ) (w : Fin m → ℝ)
    (hp : 0 ≤ p) (hp₁ : p < 1/3) (hw : ∀ i, 0 ≤ w i)
    (htotal : a+b+c+(∑ i, w i) = 1) (hab : p ≤ a+b) (hac : p ≤ a+c) (hbc : p ≤ b+c)
    (ha : 0 ≤ a) (hsmall : (1-p)*(∑ i, min (w i) (1-3*p)) ≤ p) :
    p ≤ probAboveMean (m+3) (Fin.cons a (Fin.cons b (Fin.cons c w))) p := by
  classical
  let d := ∑ i, w i
  let S (t : ℝ) : ℝ := average p (fun x => if t ≤ load w x then 1 else 0)
  let e := ∑ i, min (w i) (1-3*p)
  have lower : 1-e ≤ S (p-a)+S (p-b)+S (p-c) :=
    three_tail_cuts w hw a b c d p rfl htotal hp hp₁
  have split_load {n : ℕ} (t : ℝ) (z : Fin n → ℝ) (v : Bool) (x : Fin n → Bool) :
      load (Fin.cons t z) (Fin.cons v x) = (if v then t else 0)+load z x := by
    simp [load, Fin.sum_univ_succ]
  have decomp : probAboveMean (m+3) (Fin.cons a (Fin.cons b (Fin.cons c w))) p =
      (1-p)*((1-p)*((1-p)*S p+p*S (p-c))+p*((1-p)*S (p-b)+p)) +
        p*((1-p)*((1-p)*S (p-a)+p)+p) := by
    change average p (fun x => if p ≤ ∑ i, _ * (if x i then 1 else 0) then 1 else 0) = _
    simp only [mul_ite, mul_one, mul_zero]
    change average p (fun x => if p ≤ load (Fin.cons a (Fin.cons b (Fin.cons c w))) x then 1 else 0) = _
    rw [split_average]
    simp only [split_average (m := m+1), split_average (m := m), split_load,
      Bool.false_eq_true, if_false, if_true, zero_add]
    have pos (x : Fin m → Bool) : 0 ≤ load w x := Finset.sum_nonneg (fun i _ => by split <;> simp [hw i])
    have ab (x : Fin m → Bool) : p ≤ a+(b+load w x) := by linarith [pos x]
    have ac (x : Fin m → Bool) : p ≤ a+(c+load w x) := by linarith [pos x]
    have bc (x : Fin m → Bool) : p ≤ b+(c+load w x) := by linarith [pos x]
    have abc (x : Fin m → Bool) : p ≤ a+(b+(c+load w x)) := by linarith only [ha, hbc, pos x]
    have cut (t l : ℝ) : p ≤ t+l ↔ p-t ≤ l := by constructor <;> intro h <;> linarith
    simp only [ab, ac, bc, abc, if_true, average_const, cut, S]
    ring
  have Spos : 0 ≤ S p := by
    rw [← average_const (m := m) p 0]
    apply average_mono hp (by linarith)
    intro x
    split <;> norm_num
  rw [decomp]
  have hq : 0 ≤ 1-p := by linarith
  change (1-p)*e ≤ p at hsmall
  nlinarith only [mul_nonneg (pow_nonneg hq 3) Spos,
    mul_nonneg (mul_nonneg hp (sq_nonneg (1-p))) (sub_nonneg.mpr lower),
    mul_nonneg (mul_nonneg hp hq) (sub_nonneg.mpr hsmall)]

/-- Any packing into four classes in which three classes are singletons
already satisfies the conjecture. The fourth class can be arbitrarily large. -/
theorem three_singleton_classes {m : ℕ} (a b c p : ℝ) (w : Fin m → ℝ)
    (hp : 0 ≤ p) (hp' : p < 1/3) (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (ht : a+b+c+(∑ i, w i) = 1) (ha' : a < p) (hb : b < p) (hc : c < p)
    (hd : ∑ i, w i < p) :
    p ≤ probAboveMean (m+3) (Fin.cons a (Fin.cons b (Fin.cons c w))) p := by
  apply winning_triple_of_capped_remainder a b c p w hp hp' hw ht
      (by linarith) (by linarith) (by linarith) ha
  have capped := Finset.sum_le_sum (s := univ) (fun i _ => min_le_left (w i) (1-3*p))
  calc (1-p)*(∑ i, min (w i) (1-3*p)) ≤ (1-p)*(∑ i, w i) :=
         mul_le_mul_of_nonneg_left capped (by linarith)
       _ ≤ ∑ i, w i := mul_le_of_le_one_left (Finset.sum_nonneg (fun i _ => hw i)) (by linarith)
       _ ≤ p := hd.le

/-- A coordinate with weight at least the threshold gives the full lower bound. -/
theorem of_large_weight {m : ℕ} (w : Fin m → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (a : Fin m) (ha : p ≤ w a) : p ≤ probAboveMean m w p := by
  classical
  let d (i : Fin m) (b : Bool) : ℝ := if b then p else if i = a then 0 else 1-p
  have marg : (∑ v : Fin m → Bool, ∏ i, d i (v i)) = p := by
    rw [← Fintype.prod_sum]
    calc ∏ i, ∑ b, d i b = ∏ i : Fin m, (if i = a then p else 1) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases h : i = a <;> simp [d, h]
         _ = p := by simp
  apply marg.ge.trans
  unfold probAboveMean
  apply Finset.sum_le_sum
  intro v _
  by_cases hva : v a = true
  · have hsum : p ≤ ∑ i, w i * (if v i then 1 else 0) := ha.trans (by
      have hh := Finset.single_le_sum (f := fun i => w i * (if v i then 1 else 0))
        (fun i _ => mul_nonneg (hw i) (by split <;> norm_num)) (Finset.mem_univ a)
      simpa [hva] using hh)
    rw [if_pos hsum, mul_one]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = a
    · subst i
      simp [d, hva]
    · simp [d, h]
  · have h0 : d a (v a) = 0 := by simp [d, hva]
    rw [Finset.prod_eq_zero (Finset.mem_univ a) h0]
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro i _
      split <;> linarith
    · split <;> norm_num

private lemma disjoint_winners {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1/3) (hw : ∑ i, w i = 1) (light : ∀ i, w i < p) :
    ∃ S : Finset (Fin m), p ≤ ∑ i ∈ S, w i ∧ p ≤ ∑ i ∈ Sᶜ, w i := by
  classical
  let wins : Finset (Finset (Fin m)) := univ.filter (fun S => p ≤ ∑ i ∈ S, w i)
  have U : univ ∈ wins := mem_filter.mpr ⟨mem_univ _, by rw [hw]; linarith⟩
  obtain ⟨S, Sw, least⟩ := exists_min_image wins Finset.card ⟨_,U⟩
  have hS := (mem_filter.mp Sw).2
  have hne : S.Nonempty := by
    by_contra! e
    simp [e] at hS
    linarith
  obtain ⟨i,hi⟩ := hne
  have small : (∑ j ∈ S.erase i, w j) < p := by
    by_contra! h
    have bound := least _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (not_lt_of_ge bound) (card_erase_lt_of_mem hi)
  have add := Finset.add_sum_erase S w hi
  have comp := Finset.sum_add_sum_compl S w
  exact ⟨S, hS, by linarith [light i]⟩

/-- Uniform in all weight vectors in a given dimension. For any m this
criterion includes a left neighbourhood of 1/3. A minimal winning subset
and its complement supply a three-colouring with two simultaneous winners. -/
theorem near_one_third {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1/3) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hband : 3*p ≤ ((3:ℝ)^m+1)*p^m) : p ≤ probAboveMean m w p := by
  classical
  by_cases heavy : ∃ i, p ≤ w i
  · obtain ⟨i,hi⟩ := heavy
    exact of_large_weight w p hp.le (by linarith) hw i hi
  push Not at heavy
  obtain ⟨S, hs, hcompl⟩ := disjoint_winners w hp hp' ht heavy
  let W (x : Fin m → Fin 3) (c : Fin 3) : ℝ := if p ≤ bucket x w c then 1 else 0
  have cover (x : Fin m → Fin 3) : 1 ≤ ∑ c, W x c := by
    have sum : ∑ c, bucket x w c = 1 := by simpa [ht] using bucket_sum x w univ
    obtain ⟨j,hj⟩ : ∃ j, p ≤ bucket x w j := by
      by_contra! h
      have hsum := Finset.sum_lt_sum_of_nonempty (s := univ) Finset.univ_nonempty (fun c _ => h c)
      simp [sum] at hsum
      linarith
    have h := Finset.single_le_sum (f := W x) (fun i _ => by dsimp [W]; split <;> norm_num)
      (mem_univ j)
    simpa only [W, if_pos hj] using h
  let xstar (i : Fin m) : Fin 3 := if i ∈ S then 0 else 1
  have h0 : bucket xstar w 0 = ∑ i ∈ S, w i := by
    unfold bucket
    rw [← Finset.sum_filter]
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [xstar, hi]
  have h1 : bucket xstar w 1 = ∑ i ∈ Sᶜ, w i := by
    unfold bucket
    rw [← Finset.sum_filter]
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [xstar, hi]
  have star : 2 ≤ ∑ c, W xstar c := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    change 2 ≤ W xstar 0 + (W xstar 1 + (W xstar 2 + 0))
    have h2 : 0 ≤ W xstar 2 := by dsimp [W]; split <;> norm_num
    have h₀ : W xstar 0 = 1 := if_pos (hs.trans_eq h0.symm)
    have h₁ : W xstar 1 = 1 := if_pos (hcompl.trans_eq h1.symm)
    linarith
  have all : (3:ℝ)^m+1 ≤ ∑ x, ∑ c, W x c := by
    have hh := Finset.sum_le_sum (s := univ) (f := fun x => (1:ℝ) + if x = xstar then 1 else 0)
      (g := fun x => ∑ c, W x c) (fun x _ => by
        by_cases h : x=xstar
        · subst x; norm_num; exact star
        · simpa [h] using cover x)
    simpa [Finset.sum_add_distrib] using hh
  have per (c : Fin 3) : p^m * (∑ x, W x c) ≤ probAboveMean m w p := by
    let f (a : Fin 3) := decide (a=c)
    have marg (b : Bool) : (∑ a : Fin 3, if f a = b then p else 0) = if b then p else 2*p := by
      have one : (∑ a : Fin 3, if f a=true then p else 0) = p := by simp [f]
      cases b with
      | true => exact one
      | false =>
        have h : (∑ a : Fin 3, if f a=false then p else 0)+p = 3*p := by
          conv_lhs => rhs; rw [← one]
          rw [← Finset.sum_add_distrib]
          calc _ = ∑ _ : Fin 3, p := by
                 apply Finset.sum_congr rfl
                 intro i _
                 cases f i <;> simp
               _ = _ := by simp
        simp only [Bool.false_eq_true, if_false]; linarith
    let G (y : Fin m → Bool) : ℝ := if p ≤ load w y then 1 else 0
    have push := product_pushforward (I := Fin m) f (fun _ => p) G
    have equals : p^m * (∑ x, W x c) =
        ∑ y : Fin m → Bool, (∏ i, if y i then p else 2*p)*G y := by
      calc _ = ∑ x, (∏ _ : Fin m, p) * G (f ∘ x) := by
             rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro x _
             apply congrArg₂ (· * ·)
             · simp
             · by_cases win : p ≤ ∑ i, if x i = c then w i else 0 <;>
                 simp [G, W, bucket, load, f, Function.comp_def, win]
           _ = _ := by simpa only [marg] using push.symm
    rw [equals]
    unfold probAboveMean
    apply Finset.sum_le_sum
    intro y _
    have eq : (∑ i, w i * (if y i then 1 else 0)) = load w y := by simp [load, mul_ite]
    rw [eq]
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ G y by dsimp [G]; split <;> norm_num)
    apply Finset.prod_le_prod
    · intro i _
      split <;> linarith
    · intro i _
      cases y i <;> simp
      linarith
  have lower := mul_le_mul_of_nonneg_left all (pow_nonneg hp.le m)
  have both := Finset.sum_le_sum (s := univ) (fun c _ => per c)
  rw [← Finset.mul_sum, Finset.sum_comm] at both
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at both
  rw [mul_comm _ (p^m)] at hband
  linarith

/-- Probability of reaching a fixed real threshold with the given weights. -/
private noncomputable def tailAt {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
  average p (fun x => if u ≤ load w x then 1 else 0)

private lemma tailAt_split {m : ℕ} (p : ℝ) (w : Fin (m+1) → ℝ) (u : ℝ) :
    tailAt p w u = (1-p)*tailAt p (fun i => w i.succ) u +
      p*tailAt p (fun i => w i.succ) (u-w 0) := by
  unfold tailAt
  rw [split_average]
  have eq (x : Fin m → Bool) : u ≤ w 0 + load (fun i => w i.succ) x ↔
      u-w 0 ≤ load (fun i => w i.succ) x := by constructor <;> intro h <;> linarith
  simp only [load] at eq ⊢
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
    if_true, zero_add, eq]

private lemma tailAt_nonneg {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (u : ℝ) : 0 ≤ tailAt p w u := by
  rw [← average_const (m := m) p 0]
  exact average_mono hp hp' fun x => by split <;> norm_num

private lemma tailAt_antitone {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) : Antitone (tailAt p w) := by
  intro u v huv
  apply average_mono hp hp'
  intro x
  by_cases h : v ≤ load w x
  · simp [h, huv.trans h]
  · simp [h]; split <;> norm_num

private lemma tailAt_full {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) {u : ℝ} (hu : u ≤ 0) : tailAt p w u = 1 := by
  have h (x : Fin m → Bool) : u ≤ load w x :=
    hu.trans (Finset.sum_nonneg (fun i _ => by split <;> simp [hw i]))
  simp only [tailAt, h, if_true, average_const]

/- For complementary selections with i and j previously chosen positions,
their two odds weights are t^i and t^j. Discount the equal-exponent case
so that splitting the next coordinate preserves the lower bound. -/
private noncomputable def pairCost (t : ℝ) (i j : ℕ) : ℝ :=
  if i = j then 2*t^(i+1) else t^(max i j)

private lemma pairCost_symm (t : ℝ) (i j : ℕ) : pairCost t i j = pairCost t j i := by
  by_cases h : i=j
  · subst i; rfl
  · simp [pairCost, h, Ne.symm h, max_comm]

private lemma pairCost_le_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (i j : ℕ) :
    pairCost t i j ≤ t^i := by
  by_cases h : i=j
  · simp only [pairCost, if_pos h, pow_succ]
    nlinarith only [mul_nonneg (pow_nonneg ht i) (show 0 ≤ 1-2*t by linarith)]
  · simp only [pairCost, if_neg h]
    exact pow_le_pow_of_le_one ht (by linarith) (le_max_left _ _)

private lemma pairCost_split {t : ℝ} (ht : 1/3 ≤ t) (i j : ℕ) :
    pairCost t i j ≤ pairCost t (i+1) j + pairCost t i (j+1) := by
  have ht0 : 0 ≤ t := by linarith
  wlog hij : i ≤ j generalizing i j
  · rw [pairCost_symm t i j, pairCost_symm t (i+1) j, pairCost_symm t i (j+1), add_comm]
    exact this j i (by omega)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [pairCost, two_mul]
  · by_cases adj : i+1=j
    · subst j
      simp only [pairCost, Nat.ne_of_lt hlt, if_false, if_true,
        max_eq_right hlt.le, show i ≠ i+1+1 by omega, max_eq_right (show i ≤ i+1+1 by omega)]
      rw [pow_succ t (i+1)]
      nlinarith only [mul_nonneg (pow_nonneg ht0 (i+1)) (show 0 ≤ 3*t-1 by linarith)]
    · have gap : i+1 < j := by omega
      simp only [pairCost, Nat.ne_of_lt hlt, Nat.ne_of_lt gap, show i ≠ j+1 by omega,
        if_false, max_eq_right hlt.le, max_eq_right gap.le, max_eq_right (show i ≤ j+1 by omega)]
      linarith [pow_nonneg ht0 (j+1)]

private def markedCount {m : ℕ} (b : Fin m → Bool) : ℕ := ∑ i, if b i then 1 else 0

private theorem two_tail_lower {p t : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (ht : 1/3 ≤ t) (ht' : t ≤ 1/2) (hrel : (1-p)*t=p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
    (u v : ℝ) (i j : ℕ) (hs : u+v ≤ ∑ k, if b k then w k else 0) :
    (1-p)^(markedCount b) * pairCost t i j ≤ t^i*tailAt p w u + t^j*tailAt p w v := by
  have P : 0 ≤ p := by linarith
  have Q : 0 ≤ 1-p := by linarith
  have T : 0 ≤ t := by linarith
  induction m generalizing u v i j with
  | zero =>
    simp only [markedCount, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul] at hs ⊢
    by_cases U : u ≤ 0
    · rw [tailAt_full w hw p U, mul_one]
      exact (pairCost_le_left T ht' i j).trans (le_add_of_nonneg_right
        (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) v)))
    · rw [tailAt_full w hw p (show v ≤ 0 by linarith), mul_one, pairCost_symm t i j]
      exact (pairCost_le_left T ht' j i).trans (le_add_of_nonneg_left
        (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) u)))
  | succ m ih =>
    let z (k : Fin m) := w k.succ
    let c (k : Fin m) := b k.succ
    have hz (k) : 0 ≤ z k := hw _
    rw [Fin.sum_univ_succ] at hs
    have hc : markedCount b = (if b 0 then 1 else 0)+markedCount c := by
      simp only [markedCount, Fin.sum_univ_succ, c]
    rw [hc, tailAt_split p w u, tailAt_split p w v]
    change _ ≤ t^i*((1-p)*tailAt p z u+p*tailAt p z (u-w 0)) +
      t^j*((1-p)*tailAt p z v+p*tailAt p z (v-w 0))
    cases h : b 0 with
    | false =>
      simp only [h, Bool.false_eq_true, if_false, zero_add] at hs ⊢
      have H := ih z hz c u v i j hs
      have A := tailAt_antitone z P (by linarith) (show u-w 0 ≤ u by linarith [hw 0])
      have B := tailAt_antitone z P (by linarith) (show v-w 0 ≤ v by linarith [hw 0])
      nlinarith only [H, mul_nonneg (mul_nonneg (pow_nonneg T i) P) (sub_nonneg.mpr A),
        mul_nonneg (mul_nonneg (pow_nonneg T j) P) (sub_nonneg.mpr B)]
    | true =>
      simp only [h, if_true] at hs ⊢
      have A := ih z hz c (u-w 0) v (i+1) j (by change _ ≤ ∑ k : Fin m, if b k.succ then w k.succ else 0; linarith)
      have B := ih z hz c u (v-w 0) i (j+1) (by change _ ≤ ∑ k : Fin m, if b k.succ then w k.succ else 0; linarith)
      have H := mul_le_mul_of_nonneg_left (pairCost_split ht i j) (pow_nonneg Q (markedCount c))
      rw [mul_add] at H
      have C := mul_le_mul_of_nonneg_left (H.trans (add_le_add A B)) Q
      rw [Nat.add_comm 1, pow_succ]
      simp only [pow_succ] at C
      linear_combination C + (t^i*tailAt p z (u-w 0)+t^j*tailAt p z (v-w 0))*hrel

/-- If the marked weights total at least twice the threshold, the chance
of reaching that threshold is at least the odds times the probability of
selecting none of the marked positions. -/
theorem half_total_tail {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
    (u : ℝ) (h : 2*u ≤ ∑ i, if b i then w i else 0) :
    p/(1-p) * (1-p)^(∑ i, if b i then 1 else 0 : ℕ) ≤
      average p (fun x => if u ≤ ∑ i, (if x i then w i else 0) then 1 else 0) := by
  let t := p/(1-p)
  have hq : 0 < 1-p := by linarith
  have ht : 1/3 ≤ t := (le_div_iff₀ hq).mpr (by linarith)
  have ht' : t ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith)
  have hrel : (1-p)*t=p := by dsimp [t]; field_simp
  have L := two_tail_lower hp hp' ht ht' hrel m w hw b u u 0 0 (by linarith)
  simp only [pairCost, if_true, Nat.zero_add, pow_one, pow_zero, one_mul] at L
  change t*(1-p)^(markedCount b) ≤ tailAt p w u
  linarith

private theorem one_marked_suffices {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
    (u : ℝ) (h : ∀ i, b i = true → u ≤ w i) :
    1-(1-p)^(markedCount b) ≤ tailAt p w u := by
  induction m with
  | zero =>
    simp only [markedCount, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, sub_self]
    exact tailAt_nonneg w hp hp' u
  | succ m ih =>
    let z (k : Fin m) := w k.succ
    let c (k : Fin m) := b k.succ
    have hz (k) : 0 ≤ z k := hw _
    have ih' := ih z hz c (fun k => h k.succ)
    have A := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hp')
    have hc : markedCount b = (if b 0 then 1 else 0)+markedCount c := by
      simp only [markedCount, Fin.sum_univ_succ, c]
    rw [hc, tailAt_split]
    change _ ≤ (1-p)*tailAt p z u+p*tailAt p z (u-w 0)
    cases H : b 0 with
    | true =>
      simp only [if_true, Nat.add_comm 1, pow_succ]
      rw [tailAt_full z hz p (show u-w 0 ≤ 0 by linarith [h 0 H])]
      linarith
    | false =>
      simp only [Bool.false_eq_true, if_false, zero_add]
      have hh := tailAt_antitone z hp hp' (show u-w 0 ≤ u by linarith [hw 0])
      nlinarith only [ih', mul_nonneg hp (sub_nonneg.mpr hh)]

/-- A coordinate and every marked partner reach the quota together.
If the partners have total weight at least twice the quota, their wins
without the distinguished coordinate pay for all misses when it is selected. -/
theorem partners_of_total {m : ℕ} {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (a : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
    (partners : ∀ i, b i = true → p ≤ a+w i)
    (weight : 2*p ≤ ∑ i, if b i then w i else 0) :
    p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
  have qpos : 0 < 1-p := by linarith
  have miss := one_marked_suffices (by linarith : 0 ≤ p) (by linarith : p ≤ 1) m w hw b (p-a)
    (fun i hi => by linarith [partners i hi])
  have win := half_total_tail hp hp' m w hw b p weight
  change p/(1-p)*(1-p)^(markedCount b) ≤ tailAt p w p at win
  have wcomp := mul_le_mul_of_nonneg_left win qpos.le
  rw [← mul_assoc, show (1-p)*(p/(1-p))=p by field_simp] at wcomp
  have mcomp := mul_le_mul_of_nonneg_left miss (show 0 ≤ p by linarith)
  have eq : probAboveMean (m+1) (Fin.cons a w) p = tailAt p (Fin.cons a w) p := by
    unfold probAboveMean tailAt average load
    apply Finset.sum_congr rfl
    intro x _
    simp [mul_ite]
  rw [eq, tailAt_split]
  simpa only [Fin.cons_zero, Fin.cons_succ] using
    (show p ≤ (1-p)*tailAt p w p + p*tailAt p w (p-a) by linarith)

private lemma move_to_front {m : ℕ} (w : Fin (m+1) → ℝ) (i : Fin (m+1)) (p : ℝ) :
    probAboveMean (m+1) w p =
      probAboveMean (m+1) (Fin.cons (w i) (fun j => w (i.succAbove j))) p := by
  classical
  unfold probAboveMean
  conv_lhs => rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i)]
  conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.insertNthEquiv_apply, Fin.consEquiv_apply]
  conv_lhs => rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
  conv_rhs => rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.cons_zero, Fin.cons_succ]

/-- The winning-pair criterion in the original indexing of the problem.
The sum counts every other coordinate that can reach p with i. -/
theorem of_partner_weight {m : ℕ} (w : Fin m → ℝ) (hw : ∀ k, 0 ≤ w k) (i : Fin m)
    {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (weight : 2*p ≤ ∑ j, if j ≠ i ∧ p ≤ w i+w j then w j else 0) :
    p ≤ probAboveMean m w p := by
  classical
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [move_to_front w i p]
    let b (k : Fin m) := decide (p ≤ w i + w (i.succAbove k))
    apply partners_of_total hp hp' (w i) (fun k => w (i.succAbove k)) (fun k => hw _) b
    · intro k hk
      exact of_decide_eq_true hk
    · rw [Fin.sum_univ_succAbove _ i] at weight
      simpa [b, Fin.succAbove_ne] using weight


/-- Selecting every member of a fixed winning coalition suffices. -/
private theorem all_marked_suffice {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
    (u : ℝ) (h : u ≤ ∑ i, if b i then w i else 0) :
    p^(markedCount b) ≤ tailAt p w u := by
  induction m generalizing u with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    rw [tailAt_full w hw p h]
    simp [markedCount]
  | succ m ih =>
    let z (k : Fin m) := w k.succ
    let c (k : Fin m) := b k.succ
    have hz (k) : 0 ≤ z k := hw _
    rw [Fin.sum_univ_succ] at h
    have hc : markedCount b = (if b 0 then 1 else 0)+markedCount c := by
      simp only [markedCount, Fin.sum_univ_succ, c]
    rw [hc, tailAt_split]
    change _ ≤ (1-p)*tailAt p z u+p*tailAt p z (u-w 0)
    cases M : b 0 with
    | true =>
      simp only [M, if_true] at h
      simp only [if_true, Nat.add_comm 1, pow_succ]
      have hi := ih z hz c (u-w 0) (by
        change _ ≤ ∑ k : Fin m, if b k.succ then w k.succ else 0
        linarith)
      linarith only [mul_le_mul_of_nonneg_left hi hp,
        mul_nonneg (sub_nonneg.mpr hp') (tailAt_nonneg z hp hp' u)]
    | false =>
      simp only [M, Bool.false_eq_true, if_false, zero_add] at h
      simp only [Bool.false_eq_true, if_false, zero_add]
      have hi := ih z hz c u h
      have hh := tailAt_antitone z hp hp' (show u-w 0 ≤ u by linarith [hw 0])
      nlinarith only [hi, mul_nonneg hp (sub_nonneg.mpr hh)]

/-- The center and any of its d partners win together. A winning k-set away
from the center compensates for all its misses if q*p^k ≥ p*q^d, q=1-p.
The winning k-set is allowed to contain partners. -/
theorem partners_of_coalition {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (a : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b c : Fin m → Bool)
    (partners : ∀ i, b i = true → p ≤ a+w i)
    (win : p ≤ ∑ i, if c i then w i else 0)
    (budget : p*(1-p)^(∑ i, if b i then 1 else 0 : ℕ) ≤
      (1-p)*p^(∑ i, if c i then 1 else 0 : ℕ)) :
    p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
  have H := mul_le_mul_of_nonneg_left (all_marked_suffice hp hp' m w hw c p win) (sub_nonneg.mpr hp')
  have M := mul_le_mul_of_nonneg_left
    (one_marked_suffices hp hp' m w hw b (p-a) (fun i hi => by linarith [partners i hi])) hp
  change p*(1-p)^(markedCount b) ≤ (1-p)*p^(markedCount c) at budget
  have eq : probAboveMean (m+1) (Fin.cons a w) p = tailAt p (Fin.cons a w) p := by
    unfold probAboveMean tailAt average load
    apply Finset.sum_congr rfl
    intro x _
    simp [mul_ite]
  rw [eq, tailAt_split]
  simpa only [Fin.cons_zero, Fin.cons_succ] using
    (show p ≤ (1-p)*tailAt p w p + p*tailAt p w (p-a) by linarith)

/-- In the upper strip, six winning partners and one winning pair away
from the center suffice, even when there are arbitrarily many other weights. -/
theorem six_partners_and_pair {m : ℕ} {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (a : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (b : Fin m → Bool)
    (partners : ∀ i, b i = true → p ≤ a+w i)
    (six : 6 ≤ (∑ i, if b i then 1 else 0 : ℕ))
    (j k : Fin m) (hjk : j ≠ k) (hpair : p ≤ w j+w k) :
    p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
  classical
  let c (i : Fin m) := decide (i ∈ ({j,k} : Finset (Fin m)))
  have filterPair : univ.filter (fun i : Fin m => i ∈ ({j,k} : Finset (Fin m))) = {j,k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have pairSum : (∑ i, if c i then w i else 0) = w j+w k := by
    simp only [c, decide_eq_true_eq, ← Finset.sum_filter]
    rw [filterPair]
    simp [hjk]
  have two : (∑ i, if c i then 1 else 0 : ℕ) = 2 := by
    simp only [c, decide_eq_true_eq, ← Finset.sum_filter]
    rw [filterPair]
    simp [hjk]
  apply partners_of_coalition (by linarith) (by linarith) a w hw b c partners
    (by rw [pairSum]; exact hpair)
  rw [two]
  have hq : 0 ≤ 1-p := by linarith
  have L := pow_le_pow_of_le_one hq (show 1-p ≤ 1 by linarith) six
  have five : (1-p)^5 ≤ p := by
    calc (1-p)^5 ≤ (3/4:ℝ)^5 := pow_le_pow_left₀ hq (by linarith) 5
         _ ≤ 1/4 := by norm_num
         _ ≤ p := hp
  have P : 0 ≤ p := by linarith
  calc p*(1-p)^_ ≤ p*(1-p)^6 := mul_le_mul_of_nonneg_left L P
       _ = (1-p)*p*(1-p)^5 := by ring
       _ ≤ (1-p)*p*p := mul_le_mul_of_nonneg_left five (mul_nonneg hq P)
       _ = _ := by ring


private lemma target_tail {m : ℕ} (w : Fin m → ℝ) (p : ℝ) :
    probAboveMean m w p = tailAt p w p := by
  unfold probAboveMean tailAt average load
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_ite]

private lemma selected_sum {m : ℕ} (w : Fin m → ℝ) (s : Finset (Fin m)) :
    load w (fun i => decide (i ∈ s)) = ∑ i ∈ s, w i := by
  simp only [load, decide_eq_true_eq, ← Finset.sum_filter]
  have h : univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [h]

private lemma exchange_event {m : ℕ} (w : Fin m → ℝ) (s : Finset (Fin m)) (x : Fin m → Bool) :
    ((∑ i ∈ s, if x i then 0 else w i) < ∑ i ∈ sᶜ, if x i then w i else 0) ↔
      (∑ i ∈ s, w i) < load w x := by
  have hs : (∑ i ∈ s, if x i then w i else 0) + (∑ i ∈ s, if x i then 0 else w i) = ∑ i ∈ s, w i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp
  have ht := Finset.sum_add_sum_compl s (fun i => if x i then w i else (0:ℝ))
  unfold load
  constructor <;> intro h <;> linarith

private lemma continuous_event {m : ℕ} (f : (Fin m → Bool) → Bool) :
    Continuous (fun p : ℝ => eventProb p f) := by
  unfold eventProb average
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro i _
  cases x i <;> simp <;> fun_prop

/-- An equivalent finite-quota formulation of the full conjecture. The bias
is the weight of a specified subset S. The two quantities compared in the
event depend on disjoint coordinates, and ties in this formulation lose.
Every individual weight is smaller than the quota. Four-class packings,
the endpoint bound, and the winning-partner bound restrict the remaining inputs. -/
theorem critical_subset_reduction :
    (∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 ≤ s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        s ≤ eventProb s (fun x => decide
          ((∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0))) ↔
        (type_of% @OMA.S_arxiv_2606_30287.main) := by
  classical
  constructor
  · intro critical
    apply four_class_reduction.mp
    intro p hp hthird m w hm hw ht packed
    let losses := univ.filter (fun v : Fin m → Bool => load w v < p)
    have hloss : losses.Nonempty := by
      refine ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simp [load]
      linarith
    obtain ⟨z, hz, maxz⟩ := Finset.exists_max_image losses (load w) hloss
    let s := load w z
    let S := univ.filter (fun i => z i = true)
    have hS : ∑ i ∈ S, w i = s := by simp [S, s, load, Finset.sum_filter]
    have sp : s < p := (Finset.mem_filter.mp hz).2
    have highest {x : Fin m → Bool} (hx : load w x < p) : load w x ≤ s :=
      maxz _ (Finset.mem_filter.mpr ⟨mem_univ _,hx⟩)
    have same (x : Fin m → Bool) : s < load w x ↔ p ≤ load w x := by
      constructor
      · intro h
        exact le_of_not_gt (fun hn => (highest hn).not_gt h)
      · exact fun h => sp.trans_le h
    let f (x : Fin m → Bool) := decide (s < load w x)
    have hf : Monotone f := by
      intro x y h
      by_cases a : s < load w x
      · simp [f, a, a.trans_le (load_monotone w (fun i => (hw i).le) h)]
      · simp [f, a]
    have eq : probAboveMean m w p = eventProb p f := by
      rw [target_tail]
      unfold tailAt eventProb
      apply congrArg (average p)
      funext x
      simp only [f, decide_eq_true_eq, same]
    rw [eq]
    by_cases lo : s < 1/4
    · apply propagate (by norm_num : (0:ℝ) < 1/4) hp.le (by linarith) f hf
      have h := reciprocal 4 (by decide) m w ht
      rw [target_tail] at h
      change (1/4 : ℝ) ≤ tailAt (1/4) w (1/4) at h
      apply h.trans
      apply average_mono (by norm_num) (by norm_num)
      intro x
      by_cases hx : (1/4:ℝ) ≤ load w x
      · simp only [f, hx, lo.trans_le hx, decide_true, if_true, le_refl]
      · simp only [f, if_neg hx, decide_eq_true_eq]
        split <;> norm_num
    by_cases heavy : ∃ i, s ≤ w i
    · obtain ⟨i,hi⟩ := heavy
      rw [← eq]
      by_cases solo : p ≤ w i
      · exact of_large_weight w p (by linarith) (by linarith) (fun k => (hw k).le) i solo
      apply of_partner_weight w (fun k => (hw k).le) i hp.le hthird.le
      have wins (j) (hj : j ≠ i) : p ≤ w i+w j := by
        let U : Finset (Fin m) := {i,j}
        have hU : load w (fun l => decide (l ∈ U)) = w i+w j := by
          rw [selected_sum]; simp [U, Ne.symm hj]
        rw [← hU]
        apply (same _).mp
        rw [hU]; linarith [hw j]
      have weight : (∑ j, if j ≠ i ∧ p ≤ w i+w j then w j else 0)+w i = 1 := by
        have onlyI : (∑ j, if j=i then w j else 0) = w i := by simp
        rw [← ht, ← onlyI, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=i <;> simp [hj, wins]
      linarith
    push Not at heavy
    by_cases near : 3*p ≤ ((3:ℝ)^m+1)*p^m
    · rw [← eq]
      exact near_one_third w (by linarith) hthird.le (fun k => (hw k).le) ht near
    have s0 : 0 < s := by linarith
    have far : ((3:ℝ)^m+1)*s^m < 3*s := by
      obtain ⟨k,hk⟩ : ∃ k, m=k+1 := ⟨m-1, by omega⟩
      rw [hk, pow_succ p, ← mul_assoc, not_le] at near
      have E := lt_of_mul_lt_mul_right near (by linarith : 0 ≤ p)
      rw [hk, pow_succ s, ← mul_assoc]
      apply mul_lt_mul_of_pos_right _ s0
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le sp.le k) (by positivity)).trans_lt E
    by_cases high : ∃ i, 2*s < ∑ j, if j ≠ i ∧ s < w i+w j then w j else 0
    · obtain ⟨i,hi⟩ := high
      let M := ∑ j, if j ≠ i ∧ s < w i+w j then w j else 0
      let r := min p ((2*s+M)/4)
      have sr : s < r := lt_min sp (by change s < (2*s+M)/4; change 2*s < M at hi; linarith)
      have rp : r ≤ p := min_le_left _ _
      have cap : 2*r ≤ M := by
        have h : r ≤ (2*s+M)/4 := min_le_right _ _
        change 2*s < M at hi
        linarith
      have sameR (x : Fin m → Bool) : s < load w x ↔ r ≤ load w x :=
        ⟨fun h => rp.trans ((same x).mp h), fun h => sr.trans_le h⟩
      have pairEq (j : Fin m) (hj : j ≠ i) : s < w i+w j ↔ r ≤ w i+w j := by
        have e := sameR (fun l => decide (l ∈ ({i,j} : Finset (Fin m))))
        simpa only [selected_sum, Finset.sum_pair (Ne.symm hj)] using e
      have mass : (∑ j, if j ≠ i ∧ r ≤ w i+w j then w j else 0) = M := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=i
        · simp [hj]
        · simp [hj, pairEq j hj]
      have lower := of_partner_weight w (fun k => (hw k).le) i
        (show 1/4 ≤ r by linarith) (rp.trans hthird.le) (cap.trans_eq mass.symm)
      apply propagate (s0.trans sr) rp (by linarith) f hf
      rw [target_tail] at lower
      apply lower.trans_eq
      unfold tailAt eventProb
      apply congrArg (average r)
      funext x
      simp only [f, decide_eq_true_eq, sameR]
    push Not at high
    apply propagate (by linarith : 0 < s) sp.le (by linarith) f hf
    have packS : ∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s := by
      obtain ⟨y,hy⟩ := packed
      refine ⟨y, fun c => ?_⟩
      have e : load w (fun i => decide (y i=c)) = ∑ i, if y i=c then w i else 0 := by simp [load]
      rw [← e]
      exact highest (by rw [e]; exact hy c)
    have hc := critical m w hm hw ht S
    dsimp only at hc
    rw [hS] at hc
    have he (x : Fin m → Bool) := exchange_event w S x
    simp only [hS] at he
    simpa only [he, f] using hc (le_of_not_gt lo) (sp.trans hthird) far heavy high packS
  · intro full m w hm hw ht S
    dsimp only
    let s := ∑ i ∈ S, w i
    intro lo hi _ _ _ _
    let f (x : Fin m → Bool) := decide ((∑ i ∈ S, if x i then 0 else w i) <
      ∑ i ∈ Sᶜ, if x i then w i else 0)
    change s ≤ eventProb s f
    have closed : IsClosed {r : ℝ | r ≤ eventProb r f} := isClosed_le continuous_id (continuous_event f)
    have incl : Set.Ioc s (1/3 : ℝ) ⊆ {r : ℝ | r ≤ eventProb r f} := by
      intro r hr
      obtain ⟨sr, hr'⟩ := hr
      have h := full r (by dsimp [s] at sr; linarith) hr' m w hm hw ht
      rw [target_tail] at h
      apply h.trans
      apply average_mono (by dsimp [s] at sr; linarith) (by linarith)
      intro x
      have E := exchange_event w S x
      change _ ↔ s < load w x at E
      by_cases h' : r ≤ load w x
      · simp [f, h', E, sr.trans_le h']
      · simp [f, h']; split <;> norm_num
    apply closed.closure_subset_iff.mpr incl
    rw [closure_Ioc (show s ≠ 1/3 from ne_of_lt hi)]
    exact ⟨le_rfl, le_of_lt hi⟩


private noncomputable def strictTail {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
  average p (fun x => if u < load w x then 1 else 0)

private lemma strictTail_split {m : ℕ} (p a : ℝ) (w : Fin m → ℝ) (u : ℝ) :
    strictTail p (Fin.cons a w) u = (1-p)*strictTail p w u + p*strictTail p w (u-a) := by
  have e (v : ℝ) : u < a+v ↔ u-a < v := by constructor <;> intro h <;> linarith
  unfold strictTail
  rw [split_average]
  simp only [load, Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero, Bool.false_eq_true,
    if_false, if_true, zero_add, e]
  rfl

private lemma strictTail_zero (m : ℕ) (p : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    strictTail p w 0 = 1-(1-p)^m := by
  induction m with
  | zero => simp [strictTail, average, load]
  | succ m ih =>
    let z (i : Fin m) := w i.succ
    have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    conv_lhs => rw [E, strictTail_split]
    rw [ih z (fun j => hw j.succ)]
    have full : strictTail p z (0-w 0) = 1 := by
      have pos (x : Fin m → Bool) : 0-w 0 < load z x := by
        have nonneg : 0 ≤ load z x := Finset.sum_nonneg (fun i _ => by split <;> simp [z, (hw _).le])
        linarith [hw 0]
      simp only [strictTail, pos, if_true, average_const]
    rw [full, pow_succ]; ring

/-- At a critical pair, the cases where both distinguished coordinates are
selected and where both are omitted together pay at least p², including the
lost tie when the outside selection is empty. -/
private lemma critical_pair_extremes {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    {p : ℝ} (hp : 1/4 ≤ p) (hp' : p < 1/3) (ht : ∑ i, w i = 1-p) :
    p^2 ≤ (1-p)^2*strictTail p w p + p^2*strictTail p w 0 := by
  have P : 0 ≤ p := by linarith
  have Q : 0 < 1-p := by linarith
  have H := half_total_tail hp hp'.le m w (fun i => (hw i).le) (fun _ => true) ((1-p)/2)
    (by simp [ht]; linarith)
  simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at H
  have L : p/(1-p)*(1-p)^m ≤ strictTail p w p := by
    apply H.trans
    apply average_mono P (by linarith)
    intro x
    change (if (1-p)/2 ≤ load w x then (1:ℝ) else 0) ≤ (if p < load w x then 1 else 0)
    split_ifs <;> norm_num
    linarith
  have base := mul_le_mul_of_nonneg_left L (sq_nonneg (1-p))
  have hcancel : (1-p)^2*(p/(1-p)*(1-p)^m) = (1-p)*p*(1-p)^m := by field_simp
  rw [hcancel] at base
  rw [strictTail_zero m p w hw]
  nlinarith only [base, mul_nonneg (mul_nonneg P (show 0 ≤ 1-2*p by linarith)) (pow_nonneg Q.le m)]

/-- A designated critical pair a+b=p settles the strict formulation when
the variance of the remaining coordinates obeys the displayed product bound. -/
theorem critical_pair_of_second_moment {m : ℕ} (a b p : ℝ) (w : Fin m → ℝ)
    (hp : 1/4 ≤ p) (hp' : p < 1/3) (hw : ∀ i, 0 < w i)
    (hpair : a+b=p) (ht : ∑ i, w i = 1-p)
    (hvar : p*(1-p)*(p^2+∑ i, (w i)^2) ≤ a*b) :
    p ≤ eventProb p (fun x => decide (p < ∑ i, if x i then (Fin.cons a (Fin.cons b w)) i else 0)) := by
  have P : 0 ≤ p := by linarith
  have Q : 0 ≤ 1-p := by linarith
  obtain ⟨mean, var⟩ := moments m w p
  have vpos := mul_nonneg (mul_nonneg P Q) (Finset.sum_nonneg (s := univ) (fun i _ => sq_nonneg (w i)))
  have H : p*(1-p)*(∑ i, (w i)^2) ≤ (a-p^2)*(b-p^2) := by
    nlinarith only [hvar, show (a+b-p)*p^2=0 by rw [hpair]; ring]
  have sumpos : 0 < (a-p^2)+(b-p^2) := by
    nlinarith only [hpair, mul_pos (show 0 < p by linarith) (show 0 < 1-2*p by linarith)]
  have aprod := vpos.trans H
  have A : 0 ≤ a-p^2 := by
    by_contra! hn
    exact (not_lt_of_ge aprod) (mul_neg_of_neg_of_pos hn (by linarith))
  have B : 0 ≤ b-p^2 := by
    by_contra! hn
    exact (not_lt_of_ge aprod) (mul_neg_of_pos_of_neg (by linarith) hn)
  have cuts := paired_strict_tails p P (by linarith) (centered w p) mean
    (a-p^2) (b-p^2) A B sumpos (by rw [var]; exact H)
  have cut (c : ℝ) : average p (fun x => if -(c-p^2) < centered w p x then 1 else 0) =
      strictTail p w (p-c) := by
    apply avg_ext
    intro x
    have e : -(c-p^2) < centered w p x ↔ p-c < load w x := by
      unfold centered
      rw [ht]
      constructor <;> intro h <;> linarith
    simp only [e]
  rw [cut,cut] at cuts
  have ends := critical_pair_extremes w hw hp hp' ht
  change p ≤ average p (fun x => if decide (p < load (Fin.cons a (Fin.cons b w)) x) then 1 else 0)
  simp only [decide_eq_true_eq]
  change p ≤ strictTail p (Fin.cons a (Fin.cons b w)) p
  rw [strictTail_split, strictTail_split, strictTail_split, show p-a-b=0 by linarith]
  nlinarith only [ends, mul_nonneg (mul_nonneg P Q) (sub_nonneg.mpr cuts)]


/-- For fair coins a selection and its complement have the same law. If two
thresholds sum to less than the total weight, at least one is exceeded. -/
private lemma fair_two_cuts (m : ℕ) (w : Fin m → ℝ) (u v : ℝ)
    (h : u+v < ∑ i, w i) :
    1 ≤ strictTail (1/2) w u + strictTail (1/2) w v := by
  induction m generalizing u v with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    simp [strictTail, average, load]
    split_ifs <;> norm_num at *
    linarith
  | succ m ih =>
    let z (i : Fin m) := w i.succ
    have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    rw [Fin.sum_univ_succ] at h
    have A := ih z (u-w 0) v (by dsimp [z]; linarith)
    have B := ih z u (v-w 0) (by dsimp [z]; linarith)
    rw [E, strictTail_split, strictTail_split]
    linarith

private lemma fair_half_cut {m : ℕ} (w : Fin m → ℝ) (u : ℝ) (h : 2*u < ∑ i, w i) :
    1/2 ≤ strictTail (1/2) w u := by
  linarith [fair_two_cuts m w u u (by linarith)]

private lemma strictTail_nonneg {m : ℕ} (w : Fin m → ℝ) (u p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ strictTail p w u := by
  rw [← average_const (m := m) p 0]
  exact average_mono hp hq fun x => by split <;> norm_num

private lemma fair_half_tie (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : ℝ) (hu : 0 < u) (ht : ∑ i, w i = 2*u) : 1/4 ≤ strictTail (1/2) w u := by
  induction m with
  | zero => simp at ht; linarith
  | succ m ih =>
    let z (i : Fin m) := w i.succ
    have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    rw [Fin.sum_univ_succ] at ht
    rw [E, strictTail_split]
    by_cases h0 : 0 < w 0
    · have H := fair_half_cut z (u-w 0) (by dsimp [z]; linarith)
      linarith [strictTail_nonneg z u (1/2) (by norm_num) (by norm_num)]
    · have eq := le_antisymm (le_of_not_gt h0) (hw 0)
      rw [eq, sub_zero]
      have H := ih z (fun j => hw j.succ) (by dsimp [z]; linarith)
      linarith

private def masked {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (i : Fin m) :=
  if x i then w i else 0

private lemma strict_thinning (r p : ℝ) (m : ℕ) (w : Fin m → ℝ) (u : ℝ) :
    strictTail (r*p) w u = average r (fun x => strictTail p (masked w x) u) := by
  induction m generalizing u with
  | zero => simp [strictTail, average, load]
  | succ m ih =>
    let z (i : Fin m) := w i.succ
    have E : w = Fin.cons (w 0) z := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    have M (b : Bool) (x : Fin m → Bool) : masked w (Fin.cons b x) =
        Fin.cons (if b then w 0 else 0) (masked z x) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [masked, z]
    conv_lhs => rw [E, strictTail_split]
    conv_rhs => rw [split_average]
    simp only [M, strictTail_split, Bool.false_eq_true, if_false, if_true, sub_zero, avg_add, avg_scale]
    rw [ih z u, ih z (u-w 0)]
    ring

private lemma average_flip {m : ℕ} (r : ℝ) (f : (Fin m → Bool) → ℝ) :
    average r (fun x => f (fun i => !(x i))) = average (1-r) f := by
  classical
  let e := (Equiv.refl (Fin m)).arrowCongr Equiv.boolNot
  have E (x : Fin m → Bool) : e x = fun i => !(x i) := rfl
  let mass (x : Fin m → Bool) := ∏ i, if x i then 1-r else 1-(1-r)
  have weight (x : Fin m → Bool) : (∏ i, if x i then r else 1-r) = mass (e x) := by
    apply Finset.prod_congr rfl
    intro i _
    cases h : x i <;> simp [E, h]
  unfold average
  simpa only [weight, E, mass] using (e.sum_comp (fun x => mass x * f x))

private lemma fair_flip {m : ℕ} (f : (Fin m → Bool) → ℝ) :
    average (1/2) (fun x => f (fun i => !(x i))) = average (1/2) f := by
  convert average_flip (1/2) f using 1
  norm_num

/-- At bias one quarter, strict exceedance already has probability at least
one quarter. First split the coordinates by a fair coin, then split each
group by another fair coin. A group heavier than one half contributes at
least one half conditionally. If both groups weigh exactly one half, each
contributes at least one quarter. -/
theorem strict_one_quarter {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) :
    1/4 ≤ eventProb (1/4) (fun x => decide ((1/4:ℝ) < ∑ i, if x i then w i else 0)) := by
  simp only [eventProb, decide_eq_true_eq]
  change 1/4 ≤ strictTail (1/4) w (1/4)
  rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num, strict_thinning]
  norm_num1
  let F (x : Fin m → Bool) := strictTail (1/2) (masked w x) (1/4)
  have point (x : Fin m → Bool) : 1/2 ≤ F x + F (fun i => !(x i)) := by
    let y (i : Fin m) := !(x i)
    have total : (∑ i, masked w x i) + (∑ i, masked w y i) = 1 := by
      rw [← ht, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases h : x i <;> simp [masked, y, h]
    have pos (v : Fin m → Bool) (i : Fin m) : 0 ≤ masked w v i := by
      unfold masked
      split <;> simp [hw]
    change 1/2 ≤ strictTail (1/2) (masked w x) (1/4) + strictTail (1/2) (masked w y) (1/4)
    rcases lt_trichotomy (∑ i, masked w x i) (1/2) with small | same | big
    · linarith [fair_half_cut (masked w y) (1/4) (by linarith),
        strictTail_nonneg (masked w x) (1/4) (1/2) (by norm_num) (by norm_num)]
    · linarith [fair_half_tie m (masked w x) (pos x) (1/4) (by norm_num) (by linarith),
        fair_half_tie m (masked w y) (pos y) (1/4) (by norm_num) (by linarith)]
    · linarith [fair_half_cut (masked w x) (1/4) (by linarith),
        strictTail_nonneg (masked w y) (1/4) (1/2) (by norm_num) (by norm_num)]
  have avg := average_mono (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) point
  rw [average_const, avg_add, fair_flip] at avg
  change 1/4 ≤ average (1/2) F
  linarith

/-- Strict exceedance for every nonnegative weighting at p implies strict
exceedance at p/(1+p). Reserve a random set at the latter bias. Each time
the reserve misses or ties, the remainder has enough total weight for the
strict hypothesis at p. -/
private theorem strict_lift {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (good : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → p ≤ strictTail p w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    p/(1+p) ≤ strictTail (p/(1+p)) w (p/(1+p)) := by
  let r := p/(1+p)
  have D : 0 < 1+p := by linarith
  have R : 0 < r := div_pos hp D
  have R' : r < 1 := (div_lt_one D).mpr (by linarith)
  have coeff : (1-r)*p = r := by dsimp [r]; field_simp; ring
  let rest (x : Fin m → Bool) := masked w (fun i => !(x i))
  let P := strictTail r w r
  let F (x : Fin m → Bool) : ℝ := if r < load w x then 1 else 0
  have point (x : Fin m → Bool) :
      p + (-p)*F x ≤ strictTail p (rest x) r := by
    by_cases hit : r < load w x
    · simpa [F, hit] using strictTail_nonneg (rest x) r p hp.le hp'
    let s := ∑ i, rest x i
    have total : s+load w x = 1 := by
      unfold s load
      rw [← ht, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases b : x i <;> simp [rest, masked, b]
    have S : 0 < s := by linarith
    have nonneg (i) : 0 ≤ rest x i := by
      cases b : x i <;> simp [rest, masked, b, hw]
    have H := good m (fun i => rest x i / s) (fun i => div_nonneg (nonneg i) S.le)
      (by rw [← Finset.sum_div]; exact div_self (ne_of_gt S))
    simp only [F, if_neg hit, mul_zero, add_zero]
    apply H.trans
    apply average_mono hp.le hp'
    intro y
    have scale : load (fun i => rest x i / s) y = load (rest x) y / s := by
      unfold load
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      cases y i <;> simp
    have inc (h : p < load (fun i => rest x i / s) y) : r < load (rest x) y := by
      rw [scale, lt_div_iff₀ S] at h
      have bound := mul_le_mul_of_nonneg_right (show 1-r ≤ s by linarith) hp.le
      linarith
    by_cases h : p < load (fun i => rest x i / s) y
    · simp only [h, inc h, if_true, le_refl]
    · simp only [if_neg h]; split <;> norm_num
  have lower := average_mono R.le R'.le point
  rw [avg_add, average_const, avg_scale] at lower
  have second : average r (fun x => strictTail p (rest x) r) = P := by
    calc _ = average (1-r) (fun x => strictTail p (masked w x) r) :=
           average_flip r (fun x => strictTail p (masked w x) r)
         _ = strictTail ((1-r)*p) w r := (strict_thinning _ _ _ _ _).symm
         _ = _ := by rw [coeff]
  rw [second] at lower
  change p + (-p)*P ≤ P at lower
  change p/(1+p) ≤ P
  apply (div_le_iff₀ D).mpr
  linarith

/-- For each integer n ≥ 4, the strict mean tail at reciprocal bias 1/n
already has probability at least 1/n for every nonnegative weighting. -/
theorem strict_reciprocal {n : ℕ} (hn : 4 ≤ n) (m : ℕ) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    1/(n:ℝ) ≤ eventProb (1/n) (fun x => decide (1/(n:ℝ) < ∑ i, if x i then w i else 0)) := by
  have aux (k : ℕ) (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
      1/(4+(k:ℝ)) ≤ strictTail (1/(4+k)) w (1/(4+k)) := by
    induction k generalizing m with
    | zero =>
      have Q := strict_one_quarter w hw ht
      simpa only [Nat.cast_zero, add_zero, eventProb, decide_eq_true_eq, strictTail, load] using Q
    | succ k ih =>
      have K : (0:ℝ) < 4+k := by positivity
      have H := strict_lift (p := 1/(4+(k:ℝ))) (by positivity) (by rw [div_le_one K]; linarith [Nat.cast_nonneg (α := ℝ) k])
        ih m w hw ht
      have e : (1/(4+(k:ℝ)))/(1+1/(4+k)) = 1/(4+(k+1)) := by field_simp; ring
      simpa only [Nat.cast_succ, e] using H
  obtain ⟨k,hk⟩ : ∃ k, n=4+k := ⟨n-4, by omega⟩
  subst n
  simp only [Nat.cast_add, Nat.cast_ofNat, eventProb, decide_eq_true_eq]
  convert aux k m w hw ht using 1
  unfold strictTail load
  apply congrArg (average _)
  funext x
  split_ifs <;> rfl

/-- In each fixed dimension a strict bound at a bias r yields one uniform
interval to its right, valid simultaneously for all weight vectors.
Compactness is used only for the normalized weights in the dimension m. -/
theorem right_band_of_strict (m : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (good : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      r ≤ eventProb r (fun x => decide (r < ∑ i, if x i then w i else 0))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℝ), r ≤ p → p ≤ r+ε →
      ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        p ≤ eventProb p (fun x => decide (p < ∑ i, if x i then w i else 0)) := by
  classical
  let K : Set (Fin m → ℝ) := Set.Icc 0 1 ∩ {w | ∑ i, w i = 1}
  have compact : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  let C (f : (Fin m → Bool) → Bool) : Set (ℝ × (Fin m → ℝ)) :=
    {z | ∀ x, f x = true → z.1 < load z.2 x}
  have Copen (f : (Fin m → Bool) → Bool) : IsOpen (C f) := by
    have eq : C f = ⋂ x : {x // f x = true}, {z : ℝ × (Fin m → ℝ) | z.1 < load z.2 x.val} := by
      ext z
      simp [C]
    rw [eq]
    apply isOpen_iInter_of_finite
    intro x
    apply isOpen_lt continuous_fst
    unfold load
    apply continuous_finsetSum
    intro i _
    cases x.val i <;> simp <;> fun_prop
  let methods := {f : (Fin m → Bool) → Bool // Monotone f ∧ r ≤ eventProb r f}
  let U := ⋃ f : methods, C f.val
  have subset : ({r} : Set ℝ) ×ˢ K ⊆ U := by
    intro z hz
    obtain ⟨rfl, hz⟩ : z.1 = r ∧ z.2 ∈ K := hz
    let f (x : Fin m → Bool) := decide (z.1 < load z.2 x)
    have mono : Monotone f := by
      intro x y h
      by_cases h' : z.1 < load z.2 x
      · simp [f, h', h'.trans_le (load_monotone z.2 hz.1.1 h)]
      · simp [f, h']
    apply Set.mem_iUnion.mpr
    refine ⟨⟨f,mono,good z.2 hz.1.1 hz.2⟩,?_⟩
    intro x hx
    exact of_decide_eq_true hx
  obtain ⟨v, W, Vo, _, rv, KW, rect⟩ := generalized_tube_lemma isCompact_singleton compact
    (isOpen_iUnion fun f : methods => Copen f.val) subset
  obtain ⟨d, dpos, ball⟩ := Metric.isOpen_iff.mp Vo r (rv (Set.mem_singleton r))
  refine ⟨min (d/2) ((1-r)/2), lt_min (by positivity) (by linarith), ?_⟩
  intro p rp pp w hw ht
  have pd : p-r < d := by linarith [min_le_left (d/2) ((1-r)/2)]
  have p1 : p < 1 := by linarith [min_le_right (d/2) ((1-r)/2)]
  have pv : p ∈ v := ball (by simpa only [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr rp)] using pd)
  have wk : w ∈ K := ⟨⟨hw,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)).trans_eq ht⟩,ht⟩
  obtain ⟨f, member⟩ := Set.mem_iUnion.mp (rect (show (p,w) ∈ v ×ˢ W from ⟨pv,KW wk⟩))
  have lower := propagate hr rp p1 f.val f.property.1 f.property.2
  apply lower.trans
  apply average_mono (hr.le.trans rp) p1.le
  intro x
  by_cases h : f.val x = true
  · have e : p < ∑ i, if x i then w i else 0 := member x h
    simp only [decide_eq_true_eq, if_pos e, if_pos h, le_refl]
  · simp only [decide_eq_true_eq, if_neg h]
    split_ifs <;> norm_num

/-- For every n ≥ 4 and each fixed dimension, the conjecture holds with
strict exceedance throughout a right neighbourhood of 1/n, uniformly in the weights. -/
theorem reciprocal_right_band {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 1/n ≤ p → p ≤ 1/n+ε →
      ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        p ≤ eventProb p (fun x => decide (p < ∑ i, if x i then w i else 0)) := by
  have N : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact right_band_of_strict m (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
    (strict_reciprocal hn m)


/-- Incidence vector of a selection of coordinates. -/
private def incidence {m : ℕ} (x : Fin m → Bool) (i : Fin m) : ℝ := if x i then 1 else 0

private lemma functional_coordinates {m : ℕ} (L : StrongDual ℝ (Fin m → ℝ)) (v : Fin m → ℝ) :
    L v = ∑ i, v i * L (Pi.single i (1:ℝ)) := by
  classical
  have rep : v = ∑ i, (v i) • Pi.single i (1:ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [rep, map_sum]
  simp [map_smul]

/-- Fixed-dimension convex formulation. Every increasing event of product
probability smaller than p can be avoided by a distribution whose coordinate
marginals are exactly p. Membership in the convex hull expresses the existence
of this distribution on the losing selections. -/
theorem convex_avoidance_iff (m : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → p ≤ probAboveMean m w p) ↔
    (∀ f : (Fin m → Bool) → Bool, Monotone f → eventProb p f < p →
      (fun _ : Fin m => p) ∈ convexHull ℝ ((fun x i => if x i then (1:ℝ) else 0) '' {x | f x = false})) := by
  classical
  constructor
  · intro full f mono rare
    let vertices := incidence '' {x | f x = false}
    change (fun _ : Fin m => p) ∈ convexHull ℝ vertices
    by_contra outside
    have finite : vertices.Finite := (Set.toFinite {x : Fin m → Bool | f x = false}).image incidence
    obtain ⟨L,u,below,above⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ vertices) (finite.isClosed_convexHull ℝ) outside
    let a (i : Fin m) := L (Pi.single i (1:ℝ))
    let d (i : Fin m) := max (a i) 0
    let t := ∑ i, d i
    have bound (x : Fin m → Bool) (hx : f x = false) : L (incidence x) < u :=
      below _ (subset_convexHull ℝ vertices ⟨x,hx,rfl⟩)
    have zero : f (fun _ => false) = false := by
      by_contra! hn
      have E (x : Fin m → Bool) : f x = true := by
        have h := mono (show (fun _ : Fin m => false) ≤ x from fun i => Bool.false_le _)
        cases B : f (fun _ => false) with
        | false => contradiction
        | true => exact le_antisymm (Bool.le_true _) (B ▸ h)
      have whole : eventProb p f = 1 := by simp only [eventProb, E, if_true, average_const]
      linarith
    have upos : 0 < u := by
      have H := bound _ zero
      have eq : incidence (fun _ : Fin m => false) = 0 := by ext; simp [incidence]
      rwa [eq,map_zero] at H
    have U : u < p*t := by
      rw [functional_coordinates, ← Finset.mul_sum] at above
      exact above.trans_le (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := univ) (fun i _ => le_max_left (a i) 0)) hp.le)
    have tpos : 0 < t := pos_of_mul_pos_right (upos.trans U) hp.le
    let w (i : Fin m) := d i / t
    have W := full w (fun i => div_nonneg (le_max_right _ _) tpos.le)
      (by dsimp only [w]; rw [← Finset.sum_div, div_self tpos.ne'])
    have lose (x : Fin m → Bool) (hx : f x = false) : load w x < p := by
      let y (i : Fin m) := x i && decide (0 ≤ a i)
      have yx : y ≤ x := by intro i; cases H : x i <;> simp [y,H]
      have fy : f y = false := by
        have h := mono yx
        rw [hx] at h
        exact le_antisymm h (Bool.false_le _)
      have eq : load w x = L (incidence y)/t := by
        rw [functional_coordinates, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        change (if x i then max (a i) 0 / t else 0) =
          ((if y i then (1:ℝ) else 0) * a i)/t
        by_cases pos : 0 ≤ a i
        · cases H : x i <;> simp [y, H, pos]
        · cases H : x i <;> simp [y, H, pos, max_eq_right (le_of_not_ge pos)]
      rw [eq, div_lt_iff₀ tpos]
      exact (bound y fy).trans U
    rw [target_tail] at W
    have le : tailAt p w p ≤ eventProb p f := by
      apply average_mono hp.le hp'.le
      intro x
      cases hf : f x with
      | false => simp [not_le_of_gt (lose x hf)]
      | true => split <;> norm_num
    linarith
  · intro avoid w hw ht
    let f (x : Fin m → Bool) := decide (p ≤ load w x)
    have mono : Monotone f := by
      intro x y h
      by_cases h' : p ≤ load w x
      · simp [f, h', h'.trans (load_monotone w hw h)]
      · simp [f, h']
    have eq : probAboveMean m w p = eventProb p f := by
      rw [target_tail]; simp only [tailAt, eventProb, f, decide_eq_true_eq]
    rw [eq]
    by_contra! low
    have member := avoid f mono low
    let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := ∑ i, w i • LinearMap.proj i
    have eval (v : Fin m → ℝ) : L v = ∑ i, w i*v i := by simp [L, LinearMap.sum_apply]
    have subset : (fun (x : Fin m → Bool) i => if x i then (1:ℝ) else 0) '' {x | f x = false} ⊆
        {v | L v < p} := by
      rintro v ⟨x,hx,rfl⟩
      change L _ < p
      rw [eval]
      have H : load w x < p := by simpa [f, not_le] using hx
      simpa [load, mul_ite] using H
    have hull := convexHull_min subset (convex_halfSpace_lt L.isLinear p)
    have bad := hull member
    change L (fun _ => p) < p at bad
    rw [eval, ← Finset.sum_mul, ht, one_mul] at bad
    exact lt_irrefl _ bad

/-- A clique of pairwise winning coordinates with cardinality exceeding
1/p suffices. Only the two selected vertices of the clique are used. -/
theorem of_winning_clique {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/3) (C : Finset (Fin m))
    (mass : 1 < (C.card : ℝ)*p)
    (pairs : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → p ≤ w i+w j) :
    p ≤ probAboveMean m w p := by
  classical
  have count : 4 ≤ C.card := by
    by_contra! small
    have K : (C.card : ℝ) ≤ 3 := by exact_mod_cast (show C.card ≤ 3 by omega)
    nlinarith only [mass, hp', mul_le_mul_of_nonneg_right K hp.le]
  have D : (0:ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
  let v (i : Fin m) : ℝ := if i ∈ C then 1/(C.card : ℝ) else 0
  have vn (i) : 0 ≤ v i := by dsimp [v]; split <;> positivity
  have vt : ∑ i, v i = 1 := by
    simp only [v, ← Finset.sum_filter]
    have H : univ.filter (fun i : Fin m => i ∈ C) = C := by ext; simp
    rw [H]; simp [D.ne']
  let f (x : Fin m → Bool) := decide (1/(C.card : ℝ) < load v x)
  have mono : Monotone f := by
    intro x y h
    by_cases hit : 1/(C.card : ℝ) < load v x
    · simp only [f,hit,hit.trans_le (load_monotone v vn h),decide_true,le_refl]
    · simp only [f,hit,decide_false]
      exact Bool.false_le _
  have lower : 1/(C.card : ℝ) ≤ eventProb (1/C.card) f := strict_reciprocal count m v vn vt
  have H := propagate (one_div_pos.mpr D) ((div_le_iff₀ D).mpr (by linarith [mul_comm p (C.card : ℝ)]))
    (show p < 1 by linarith) f mono lower
  rw [target_tail]
  apply H.trans
  apply average_mono hp.le (by linarith)
  intro x
  by_cases hit : 1/(C.card : ℝ) < load v x
  · let S := C.filter (fun i => x i = true)
    have cut : load v x = (S.card : ℝ) / C.card := by
      have e (i) : (if x i then v i else 0) = if i ∈ S then 1/(C.card : ℝ) else 0 := by
        by_cases c : i ∈ C <;> cases h : x i <;> simp [v,S,c,h]
      simp only [load, e, ← Finset.sum_filter]
      have eq : univ.filter (fun i : Fin m => i ∈ S) = S := by ext; simp
      rw [eq]; simp [div_eq_mul_inv]
    rw [cut, div_lt_div_iff_of_pos_right D] at hit
    obtain ⟨i, hi, j, hj, ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by exact_mod_cast hit)
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have cover := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({i,j} : Finset (Fin m)) ⊆ univ from subset_univ _)
      (f := fun k => if x k then w k else 0) (fun k _ _ => by split <;> simp [hw])
    rw [Finset.sum_pair ne, if_pos hi'.2, if_pos hj'.2] at cover
    have win : p ≤ load w x := (pairs i hi'.1 j hj'.1 ne).trans cover
    change _ ≤ if p ≤ load w x then (1:ℝ) else 0
    rw [if_pos win]
    split <;> norm_num
  · simp only [f, hit, decide_false, Bool.false_eq_true, if_false]
    split <;> norm_num

/-- The full conjectured inequality holds, in arbitrary dimension and at
every bias up to one third, whenever every winning coalition contains a
winning singleton or a winning pair. -/
theorem of_winning_singletons_and_pairs {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/3)
    (small_winner : ∀ S : Finset (Fin m), p ≤ ∑ i ∈ S, w i →
      (∃ i ∈ S, p ≤ w i) ∨ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ p ≤ w i+w j) :
    p ≤ probAboveMean m w p := by
  classical
  rcases hp.eq_or_lt with rfl | pos
  · rw [target_tail]; exact tailAt_nonneg w le_rfl (by norm_num) 0
  by_cases heavy : ∃ i, p ≤ w i
  · obtain ⟨i,hi⟩ := heavy
    exact of_large_weight w p hp (by linarith) hw i hi
  push Not at heavy
  let H := univ.filter (fun i => p ≤ 2*w i)
  let L := Hᶜ
  have inH {i} (h : i ∈ H) : p ≤ 2*w i := (Finset.mem_filter.mp h).2
  have inL {i} (h : i ∈ L) : 2*w i < p := by
    have no : i ∉ H := Finset.mem_compl.mp h
    simpa [H,not_le] using no
  have clique : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → p ≤ w i+w j := by
    intro i hi j hj _; linarith [inH hi, inH hj]
  by_cases many : 1 < (H.card : ℝ)*p
  · exact of_winning_clique w hw pos hp' H many clique
  have losses (S : Finset (Fin m))
      (none : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i+w j < p) : (∑ i ∈ S, w i) < p := by
    by_contra! win
    rcases small_winner S win with ⟨i,_,hi⟩ | ⟨i,hi,j,hj,ne,pair⟩
    · exact (heavy i).not_ge hi
    · exact (none i hi j hj ne).not_ge pair
  have light := losses L (fun i hi j hj _ => by linarith [inL hi,inL hj])
  have total : (∑ i ∈ H, w i) + (∑ i ∈ L, w i) = 1 := (Finset.sum_add_sum_compl H w).trans ht
  have bounded (S : Finset (Fin m)) : (∑ i ∈ S, w i) ≤ (S.card : ℝ)*p := by
    simpa using Finset.sum_le_sum (s := S) (fun i _ => (heavy i).le)
  have need : 1 < ((H.card : ℝ)+1)*p := by linarith [bounded H]
  have hn : H.Nonempty := by
    by_contra! e
    simp [e] at need
    linarith
  obtain ⟨i,hi,least⟩ := Finset.exists_min_image H w hn
  by_cases cross : ∃ j ∈ L, p ≤ w i+w j
  · obtain ⟨j,hj,ij⟩ := cross
    have notH := Finset.mem_compl.mp hj
    apply of_winning_clique w hw pos hp' (insert j H)
    · simpa [Finset.card_insert_of_notMem notH] using need
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with aEq | aMem <;> rcases Finset.mem_insert.mp hb with bEq | bMem
    · exact False.elim (ne (aEq.trans bEq.symm))
    · rw [aEq]; linarith [least b bMem]
    · rw [bEq]; linarith [least a aMem]
    · exact clique a aMem b bMem ne
  push Not at cross
  have out : i ∉ L := fun h => (Finset.mem_compl.mp h) hi
  have last := losses (insert i L) (by
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with aEq | aMem <;> rcases Finset.mem_insert.mp hb with bEq | bMem
    · exact False.elim (ne (aEq.trans bEq.symm))
    · rw [aEq]; exact cross b bMem
    · rw [bEq]; linarith [cross a aMem]
    · linarith [inL aMem,inL bMem])
  rw [Finset.sum_insert out] at last
  have cap := bounded (H.erase i)
  have card : ((H.erase i).card : ℝ)+1 = H.card := by exact_mod_cast Finset.card_erase_add_one hi
  have sum := Finset.add_sum_erase H w hi
  nlinarith only [total, last, cap, sum, many, show ((H.erase i).card : ℝ)*p+p = H.card*p by nlinarith [congrArg (fun x : ℝ => x*p) card]]


/-- Merging a and b preserves a lower bound when they are never jointly
indispensable. Conditioning on the remaining bits proves the comparison for
every bias and every nonnegative pair, with ties counted as successes. -/
theorem merge_without_joint_witness {m : ℕ} (w : Fin m → ℝ) (a b p : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : p ≤ 1)
    (separate : ∀ x : Fin m → Bool, p ≤ a+b+(∑ i, if x i then w i else 0) →
      p ≤ a+(∑ i, if x i then w i else 0) ∨ p ≤ b+(∑ i, if x i then w i else 0)) :
    probAboveMean (m+1) (Fin.cons (a+b) w) p ≤
      probAboveMean (m+2) (Fin.cons a (Fin.cons b w)) p := by
  have mixed : tailAt p w p + tailAt p w (p-(a+b)) ≤ tailAt p w (p-a) + tailAt p w (p-b) := by
    unfold tailAt
    rw [← avg_add, ← avg_add]
    apply average_mono hp hq
    intro x
    have sep (h : p-(a+b) ≤ load w x) : p-a ≤ load w x ∨ p-b ≤ load w x := by
      obtain h | h := separate x (by change p ≤ a+b+load w x; linarith)
      · left; change p ≤ a+load w x at h; linarith
      · right; change p ≤ b+load w x at h; linarith
    by_cases H : p ≤ load w x
    · have A : p-a ≤ load w x := by linarith
      have B : p-b ≤ load w x := by linarith
      have AB : p-(a+b) ≤ load w x := by linarith
      simp only [H,A,B,AB,if_true,le_refl]
    · by_cases AB : p-(a+b) ≤ load w x
      · rcases sep AB with A | B
        · simp only [if_neg H, if_pos AB, if_pos A]; split_ifs <;> norm_num
        · simp only [if_neg H, if_pos AB, if_pos B]; split_ifs <;> norm_num
      · simp only [if_neg H,if_neg AB]; split_ifs <;> norm_num
  rw [target_tail, target_tail, tailAt_split, tailAt_split p (Fin.cons a (Fin.cons b w))]
  simp only [Fin.cons_succ, Fin.cons_zero]
  rw [tailAt_split, tailAt_split]
  simp only [Fin.cons_succ, Fin.cons_zero, sub_sub]
  nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sub_nonneg.mpr mixed)]

/-- Compensation used by the rank-three argument. If the center wins with
any two other coordinates, sixteen independent trials bound its conditional
miss probability. Two distinct outside witnesses supply the other term. -/
theorem rank_three_budget {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) :
    p*((1-p)^16+16*p*(1-p)^15) ≤ (1-p)*(2-p)*p^3 := by
  have P : 0 ≤ p := by linarith
  have Q : 0 ≤ 1-p := by linarith
  have small : (1-p)^14 ≤ (3/4:ℝ)^14 := pow_le_pow_left₀ Q (by linarith) 14
  have K : 19*(1-p)^14 ≤ p*(2-p) := by
    have pp : (1/4:ℝ)*(5/3) ≤ p*(2-p) := mul_le_mul hp (by linarith) (by norm_num) P
    calc 19*(1-p)^14 ≤ 19*(3/4:ℝ)^14 := by linarith
         _ ≤ (1/4:ℝ)*(5/3) := by norm_num
         _ ≤ _ := pp
  calc p*((1-p)^16+16*p*(1-p)^15) = (p*(1-p)) * ((1-p)^14*(1+15*p)) := by ring
       _ ≤ (p*(1-p))*((1-p)^14*(19*p)) := by gcongr; linarith
       _ = ((p*(1-p))*p)*(19*(1-p)^14) := by ring
       _ ≤ ((p*(1-p))*p)*(p*(2-p)) := mul_le_mul_of_nonneg_left K (mul_nonneg (mul_nonneg P Q) P)
       _ = _ := by ring

private noncomputable def atMostOne (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (1-p)*atMostOne p n+p*(1-p)^n

private lemma atMostOne_antitone {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) : Antitone (atMostOne p) := by
  have zero_bound (n : ℕ) : (1-p)^n ≤ atMostOne p n := by
    induction n with
    | zero => simp [atMostOne]
    | succ n ih =>
      rw [atMostOne,pow_succ]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ih),
        mul_nonneg hp (pow_nonneg (sub_nonneg.mpr hq) n)]
  apply antitone_nat_of_succ_le
  intro n
  rw [atMostOne]
  nlinarith only [mul_nonneg hp (sub_nonneg.mpr (zero_bound n))]

private lemma any_two_suffice (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p u : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (pairs : ∀ i j : Fin m, i ≠ j → u ≤ w i+w j) :
    1-atMostOne p m ≤ tailAt p w u := by
  induction m with
  | zero => simpa only [atMostOne, sub_self] using tailAt_nonneg w hp hq u
  | succ m ih =>
    let z (i : Fin m) := w i.succ
    have P := ih z (fun i => hw i.succ) (fun i j ne => pairs i.succ j.succ (Fin.succ_injective _ |>.ne ne))
    have Q := one_marked_suffices hp hq m z (fun i => hw i.succ) (fun _ => true)
      (u-w 0) (fun i _ => by dsimp [z]; linarith [pairs 0 i.succ (Fin.succ_ne_zero i).symm])
    simp only [markedCount, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at Q
    rw [atMostOne, tailAt_split]
    change 1-((1-p)*atMostOne p m+p*(1-p)^m) ≤ (1-p)*tailAt p z u+p*tailAt p z (u-w 0)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr P),
      mul_nonneg hp (sub_nonneg.mpr Q)]

private lemma cylinder_mass {m : ℕ} (p : ℝ) (A B : Finset (Fin m)) (disj : Disjoint A B) :
    average p (fun x => if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ B, x i = false) then 1 else 0) =
      p^A.card*(1-p)^B.card := by
  classical
  let d (i : Fin m) (b : Bool) : ℝ := if i ∈ A then (if b then p else 0) else
    if i ∈ B then (if b then 0 else 1-p) else (if b then p else 1-p)
  have eq (x : Fin m → Bool) : (∏ i, if x i then p else 1-p) *
      (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ B, x i = false) then 1 else 0) = ∏ i, d i (x i) := by
    split_ifs with hit
    · rw [mul_one]
      apply Finset.prod_congr rfl
      intro i _
      by_cases a : i ∈ A
      · simp [d,a,hit.1 i a]
      by_cases b : i ∈ B <;> simp [d,a,b,hit.2]
    · rw [mul_zero]
      push Not at hit
      by_cases pos : ∀ i ∈ A, x i = true
      · obtain ⟨i,ib,ix⟩ := hit pos
        have apart : i ∉ A := fun ia => Finset.disjoint_left.mp disj ia ib
        exact (Finset.prod_eq_zero (mem_univ i) (by cases h : x i <;> simp_all [d] : d i (x i) = 0)).symm
      · push Not at pos
        obtain ⟨i,ia,ix⟩ := pos
        exact (Finset.prod_eq_zero (mem_univ i) (by cases h : x i <;> simp_all [d] : d i (x i) = 0)).symm
  unfold average
  simp only [eq, ← Fintype.prod_sum]
  have per (i : Fin m) : (∑ b : Bool, d i b) =
      (if i ∈ A then p else 1)*(if i ∈ B then 1-p else 1) := by
    by_cases a : i ∈ A
    · have b := Finset.disjoint_left.mp disj a
      simp [d,a,b]
    by_cases b : i ∈ B <;> simp [d,a,b]
  simp only [per, Finset.prod_mul_distrib]
  simp

/-- If removing the center and any one further coordinate still leaves a
winning set of size at most three, the no-center win probability is at
least p³(2-p). The center, when selected, can be paired with any two of at
least sixteen other coordinates. -/
theorem center_with_any_two {m : ℕ} (hm : 16 ≤ m) (a : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (pairs : ∀ j k : Fin m, j ≠ k → p ≤ a+w j+w k)
    (T U : Finset (Fin m)) (i : Fin m) (it : i ∈ T) (iu : i ∉ U)
    (t3 : T.card ≤ 3) (u3 : U.card ≤ 3)
    (winT : p ≤ ∑ j ∈ T, w j) (winU : p ≤ ∑ j ∈ U, w j) :
    p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
  classical
  have P : 0 ≤ p := by linarith
  have Q : 0 ≤ 1-p := by linarith
  have p1 : p ≤ 1 := by linarith
  let E (x : Fin m → Bool) : ℝ := if (∀ j ∈ T, x j = true) ∧ (∀ j ∈ (∅ : Finset (Fin m)), x j = false) then 1 else 0
  let F (x : Fin m → Bool) : ℝ := if (∀ j ∈ U, x j = true) ∧ (∀ j ∈ ({i} : Finset (Fin m)), x j = false) then 1 else 0
  have ea : average p E = p^T.card := by simpa [E] using cylinder_mass p T ∅ (by simp)
  have fa : average p F = p^U.card*(1-p) := by
    simpa only [F, card_singleton, pow_one] using (cylinder_mass p U {i} (by simpa using iu))
  have selected (x : Fin m → Bool) (S : Finset (Fin m)) (h : ∀ j ∈ S, x j = true) :
      (∑ j ∈ S, w j) ≤ load w x := by
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => if x j then w j else 0)
      (subset_univ S) (fun j _ _ => by split <;> simp [hw])
    have e : (∑ j ∈ S, if x j then w j else 0) = ∑ j ∈ S, w j :=
      Finset.sum_congr rfl fun j hj => if_pos (h j hj)
    rwa [e] at sub
  have lo : average p (fun x => E x+F x) ≤ tailAt p w p := by
    apply average_mono P p1
    intro x
    let A := (∀ j ∈ T, x j = true) ∧ (∀ j ∈ (∅ : Finset (Fin m)), x j = false)
    let B := (∀ j ∈ U, x j = true) ∧ (∀ j ∈ ({i} : Finset (Fin m)), x j = false)
    change (if A then (1:ℝ) else 0) + (if B then 1 else 0) ≤ if p ≤ load w x then 1 else 0
    by_cases t : A
    · have yes := winT.trans (selected x T t.1)
      have no : ¬B := by
        intro both
        have contra := both.2 i (by simp)
        rw [t.1 i it] at contra
        contradiction
      rw [if_pos t,if_neg no,if_pos yes]; norm_num
    · by_cases u : B
      · have yes := winU.trans (selected x U u.1)
        rw [if_neg t,if_pos u,if_pos yes]; norm_num
      · rw [if_neg t,if_neg u]; split <;> norm_num
  rw [avg_add, ea, fa] at lo
  have wt := pow_le_pow_of_le_one P p1 t3
  have wu := pow_le_pow_of_le_one P p1 u3
  have outside : (2-p)*p^3 ≤ tailAt p w p := by nlinarith only [lo,wt,mul_nonneg Q (sub_nonneg.mpr wu)]
  have inside := any_two_suffice m w hw p (p-a) P p1 (fun j k h => by linarith [pairs j k h])
  have miss := atMostOne_antitone P p1 hm
  have value : atMostOne p 16 = (1-p)^16+16*p*(1-p)^15 := by norm_num [atMostOne]; ring
  rw [value] at miss
  rw [target_tail,tailAt_split]
  simp only [Fin.cons_zero,Fin.cons_succ]
  nlinarith only [rank_three_budget hp hp',mul_nonneg Q (sub_nonneg.mpr outside),
    mul_nonneg P (sub_nonneg.mpr inside), mul_nonneg P (sub_nonneg.mpr miss)]


/-- Each winning selection contains a winning subselection of at most three coordinates. -/
private def threeWitnesses {m : ℕ} (p : ℝ) (w : Fin m → ℝ) : Prop :=
  ∀ x, p ≤ load w x → ∃ y, y ≤ x ∧ markedCount y ≤ 3 ∧ p ≤ load w y

private lemma selected_cons {m : ℕ} (a : ℝ) (w : Fin m → ℝ) (b : Bool) (x : Fin m → Bool) :
    load (Fin.cons a w) (Fin.cons b x) = (if b then a else 0)+load w x := by
  simp [load,Fin.sum_univ_succ]

private lemma count_cons {m : ℕ} (b : Bool) (x : Fin m → Bool) :
    markedCount (Fin.cons b x) = (if b then 1 else 0)+markedCount x := by
  simp only [markedCount,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

private lemma rank_permute {m : ℕ} (e : Equiv.Perm (Fin m)) (w : Fin m → ℝ)
    {p : ℝ} (rank : threeWitnesses p w) : threeWitnesses p (w ∘ e) := by
  have L (v : Fin m → Bool) : load (w ∘ e) (v ∘ e) = load w v :=
    Equiv.sum_comp e (fun i => if v i then w i else 0)
  have N (v : Fin m → Bool) : markedCount (v ∘ e) = markedCount v :=
    Equiv.sum_comp e (fun i => if v i then (1:ℕ) else 0)
  intro x win
  let z := x ∘ e.symm
  have inv : z ∘ e = x := by ext; simp [z]
  obtain ⟨y,yz,card,hit⟩ := rank z (by rwa [← L,inv])
  refine ⟨y ∘ e, fun i => ?_, by rwa [N], by rwa [L]⟩
  simpa [z] using yz (e i)

private lemma prob_permute {m : ℕ} (w : Fin m → ℝ) (p : ℝ) (e : Equiv.Perm (Fin m)) :
    probAboveMean m (w ∘ e) p = probAboveMean m w p := by
  classical
  let E := e.symm.arrowCongr (Equiv.refl Bool)
  have ev (x : Fin m → Bool) : E x = x ∘ e := rfl
  unfold probAboveMean
  conv_lhs => rw [← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro x _
  have W := Equiv.prod_comp e (fun i => if x i then p else 1-p)
  have L := Equiv.sum_comp e (fun i => w i*(if x i then (1:ℝ) else 0))
  simp only [ev,Function.comp_apply] at *
  rw [W,L]

private lemma merge_threeWitnesses {m : ℕ} {a b p : ℝ} (w : Fin m → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (rank : threeWitnesses p (Fin.cons a (Fin.cons b w))) :
    threeWitnesses p (Fin.cons (a+b) w) := by
  intro x win
  obtain ⟨v,z,rfl⟩ := Fin.exists_cons x
  obtain ⟨y,yx,card,hit⟩ := rank (Fin.cons v (Fin.cons v z)) (by
    rw [selected_cons,selected_cons]; rw [selected_cons] at win
    cases v <;> simp_all
    linarith)
  obtain ⟨c,y,rfl⟩ := Fin.exists_cons y
  obtain ⟨d,y,rfl⟩ := Fin.exists_cons y
  have C := yx 0
  have D := yx (Fin.succ 0)
  have rest (i : Fin m) := yx i.succ.succ
  simp only [Fin.cons_zero,Fin.cons_succ] at C D rest
  rw [count_cons,count_cons] at card
  rw [selected_cons,selected_cons] at hit
  refine ⟨Fin.cons (c || d) y,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (c || d) ≤ v
      cases c <;> cases d <;> cases v <;> first | decide | exact C | exact D
    · exact rest j
  · rw [count_cons]
    cases c <;> cases d <;> simp_all
    omega
  · rw [selected_cons]
    cases c <;> cases d <;> simp_all <;> linarith

private lemma tail_threeWitnesses {m : ℕ} (a : ℝ) (w : Fin m → ℝ) {p : ℝ}
    (rank : threeWitnesses p (Fin.cons a w)) : threeWitnesses p w := by
  intro x hit
  obtain ⟨y,le,card,win⟩ := rank (Fin.cons false x) (by simpa [selected_cons] using hit)
  obtain ⟨b,z,rfl⟩ := Fin.exists_cons y
  have B := le 0
  simp only [Fin.cons_zero] at B
  have e : b = false := le_antisymm B (Bool.false_le _)
  subst b
  exact ⟨z,fun i => le i.succ,by simpa [count_cons] using card,by simpa [selected_cons] using win⟩

private lemma bound_load_by_count {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (M : ℝ)
    (cap : ∀ i, w i ≤ M) : load w x ≤ (markedCount x : ℝ)*M := by
  unfold load markedCount
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  cases x i <;> simp [cap]

private lemma small_pair_separates {m : ℕ} {a b M p : ℝ} (w : Fin m → ℝ) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ M) (small : a+b+M < p)
    (rank : threeWitnesses p (Fin.cons a (Fin.cons b w))) :
    ∀ x : Fin m → Bool, p ≤ a+b+load w x → p ≤ a+load w x ∨ p ≤ b+load w x := by
  intro x yes
  obtain ⟨y,yx,card,hit⟩ := rank (Fin.cons true (Fin.cons true x))
    (by simp only [selected_cons,if_true]; linarith)
  obtain ⟨c,y,rfl⟩ := Fin.exists_cons y
  obtain ⟨d,y,rfl⟩ := Fin.exists_cons y
  have rest : y ≤ x := fun i => yx i.succ.succ
  rw [count_cons,count_cons] at card
  rw [selected_cons,selected_cons] at hit
  have diff := bound_load_by_count w y M cap
  by_cases both : c = true ∧ d = true
  · obtain ⟨rfl,rfl⟩ := both
    simp at card hit
    have n : markedCount y ≤ 1 := by omega
    have cM := mul_le_mul_of_nonneg_right (show (markedCount y : ℝ) ≤ 1 by exact_mod_cast n) hM
    linarith
  · have sub := load_monotone w hw rest
    cases c <;> cases d <;> simp_all <;> first | left; linarith | right; linarith

private lemma threeWitnesses_sets {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (rank : threeWitnesses p w)
    (S : Finset (Fin m)) (hit : p ≤ ∑ i ∈ S, w i) :
    ∃ T ⊆ S, T.card ≤ 3 ∧ p ≤ ∑ i ∈ T, w i := by
  classical
  let x (i : Fin m) := decide (i ∈ S)
  have ist : univ.filter (fun i : Fin m => i ∈ S) = S := by ext; simp
  have H : load w x = ∑ i ∈ S, w i := by simp only [x,load,decide_eq_true_eq,← Finset.sum_filter,ist]
  obtain ⟨y,yx,card,win⟩ := rank x (hit.trans_eq H.symm)
  let T := univ.filter (fun i => y i = true)
  refine ⟨T,?_,?_,?_⟩
  · intro i hi
    have h := yx i
    have ye := (Finset.mem_filter.mp hi).2
    by_contra hn
    simp only [ye,x,hn,decide_false] at h
    exact (by decide : ¬(true ≤ false)) h
  · simpa [markedCount,T,← Finset.sum_filter] using card
  · simpa [load,T,Finset.sum_filter] using win

private lemma center_of_threeWitnesses {m : ℕ} (hm : 16 ≤ m) (a : ℝ) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (light : ∀ i, w i < p) (acap : a < p) (ht : a+∑ i, w i = 1)
    (rank : threeWitnesses p (Fin.cons a w))
    (pairs : ∀ j k : Fin m, j ≠ k → p ≤ a+w j+w k) :
    p ≤ probAboveMean (m+1) (Fin.cons a w) p := by
  classical
  have tail := tail_threeWitnesses a w rank
  obtain ⟨T,_,tc,tw⟩ := threeWitnesses_sets w tail univ (by linarith)
  have ne : T.Nonempty := by by_contra! e; simp [e] at tw; linarith
  obtain ⟨i,it⟩ := ne
  have mass := Finset.add_sum_erase univ w (mem_univ i)
  obtain ⟨U,sub,uc,uw⟩ := threeWitnesses_sets w tail (univ.erase i) (by linarith [light i])
  exact center_with_any_two hm a w hw hp hp' pairs T U i it
    (fun hi => Finset.notMem_erase i univ (sub hi)) tc uc tw uw

private lemma sorted_rank_three_step {d : ℕ} (size : 17 ≤ d+2) (v : Fin (d+2) → ℝ)
    (sorted : Monotone v) (hn : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1) {p : ℝ}
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (rank : threeWitnesses p v)
    (lower : ∀ z : Fin (d+1) → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j = 1 →
      threeWitnesses p z → p ≤ probAboveMean (d+1) z p) :
    p ≤ probAboveMean (d+2) v p := by
  classical
  by_cases heavy : ∃ i, p ≤ v i
  · obtain ⟨i,hi⟩ := heavy
    exact of_large_weight v p (by linarith) (by linarith) hn i hi
  push Not at heavy
  let a := v 0
  let b := v (Fin.succ (0 : Fin (d+1)))
  let c := v (Fin.last (d+1))
  by_cases high : p ≤ a+b+c
  · let t (i : Fin (d+1)) := v i.castSucc
    let e := (finRotate (d+2)).symm
    have rot : v ∘ e = Fin.cons c t := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply,Fin.cons_zero]
        apply congrArg v
        exact (finRotate _).symm_apply_eq.mpr (finRotate_last.symm)
      · simp only [Function.comp_apply,Fin.cons_succ]
        apply congrArg v
        exact (finRotate _).symm_apply_eq.mpr (finRotate_of_lt j.isLt).symm
    have sum := (Equiv.sum_comp e v).trans ht
    change (∑ i, (v ∘ e) i) = 1 at sum
    rw [rot,Fin.sum_univ_succ] at sum
    have perm := rank_permute e v rank
    rw [rot] at perm
    rw [← prob_permute v p e,rot]
    apply center_of_threeWitnesses (by omega) c t (fun i => hn _) hp hp' (fun i => heavy _) (heavy _) (by simpa using sum) perm
    intro j k ne
    have J : a ≤ t j := sorted (Fin.zero_le j.castSucc)
    have K : a ≤ t k := sorted (Fin.zero_le k.castSucc)
    by_cases j0 : j.val=0
    · have kn : 1 ≤ k.val := by
        by_contra! h
        apply ne
        exact Fin.ext (by omega)
      have lb : b ≤ t k := sorted (show (0 : Fin (d+1)).succ ≤ k.castSucc from kn)
      linarith
    · have lb : b ≤ t j := sorted (show (0 : Fin (d+1)).succ ≤ j.castSucc by change 1 ≤ j.val; omega)
      linarith
  · let z (i : Fin d) := v i.succ.succ
    have vv : v = Fin.cons a (Fin.cons b z) := by
      ext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun k => ?_) j
      rfl
    have R : threeWitnesses p (Fin.cons a (Fin.cons b z)) := by rwa [← vv]
    have merged := merge_threeWitnesses z (hn _) (hn _) R
    have all := lower (Fin.cons (a+b) z) (fun i => Fin.cases (add_nonneg (hn _) (hn _)) (fun j => hn j.succ.succ) i)
      (by
        rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at ht
        rw [Fin.sum_univ_succ]
        change a+(b+∑ i, z i)=1 at ht
        change (a+b)+(∑ i, z i)=1
        linarith) merged
    rw [vv]
    apply all.trans
    apply merge_without_joint_witness z a b p (hn _) (hn _) (by linarith) (by linarith)
    exact small_pair_separates z (hn _) (hn _) (fun j => hn _) (fun j => sorted (Fin.le_last _)) (lt_of_not_ge high) R

/-- The case of arbitrary dimension with all minimal winners of size at most
three reduces to the ordinary inequality through dimension sixteen. The
included exact certificate establishes this finite premise. -/
theorem rank_three_from_sixteen {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (base : ∀ n ≤ 16, ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → p ≤ probAboveMean n w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (rank : ∀ x : Fin m → Bool, p ≤ ∑ i, (if x i then w i else 0) →
      ∃ y : Fin m → Bool, y ≤ x ∧ (∑ i, if y i then 1 else 0 : ℕ) ≤ 3 ∧
        p ≤ ∑ i, if y i then w i else 0) : p ≤ probAboveMean m w p := by
  change threeWitnesses p w at rank
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m ≤ 16
    · exact base m small w hw ht
    obtain ⟨d,rfl⟩ : ∃ d, m=d+2 := ⟨m-2,by omega⟩
    let e := Tuple.sort w
    rw [← prob_permute w p e]
    apply sorted_rank_three_step (by omega) (w ∘ e) (Tuple.monotone_sort w)
      (fun j => hw _) ((Equiv.sum_comp e w).trans ht) hp hp' (rank_permute e w rank)
    exact ih (d+1) (by omega)


/-- The outstanding arbitrary-dimensional case can be restricted to a game
with an inclusion-minimal winning set of at least four coordinates. -/
theorem rank_four_reduction
    (base : ∀ p : ℝ, 1/4 ≤ p → p ≤ 1/3 → ∀ n ≤ 16, ∀ w : Fin n → ℝ,
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → p ≤ probAboveMean n w p)
    (large : ∀ p : ℝ, 1/4 < p → p < 1/3 → ∀ m : ℕ, 17 ≤ m → ∀ w : Fin m → ℝ,
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (∃ S : Finset (Fin m), 4 ≤ S.card ∧ p ≤ ∑ i ∈ S, w i ∧
        ∀ T ⊂ S, (∑ i ∈ T, w i) < p) → p ≤ probAboveMean m w p) :
    type_of% @OMA.S_arxiv_2606_30287.main := by
  classical
  apply upper_strip_iff.mp
  intro p lo hi m w _ hw ht
  rcases hi.lt_or_eq with hi | rfl
  · by_cases small : m ≤ 16
    · exact base p lo.le hi.le m small w (fun i => (hw i).le) ht
    by_cases four : ∃ S : Finset (Fin m), 4 ≤ S.card ∧ p ≤ ∑ i ∈ S, w i ∧
        ∀ T ⊂ S, (∑ i ∈ T, w i) < p
    · exact large p lo hi m (by omega) w hw ht four
    apply rank_three_from_sixteen lo.le hi.le (base p lo.le hi.le) m w (fun i => (hw i).le) ht
    intro x hit
    let A := univ.filter (fun i => x i = true)
    let W := A.powerset.filter (fun T => p ≤ ∑ i ∈ T, w i)
    have wa : A ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl A),
      by simpa [A,Finset.sum_filter] using hit⟩
    obtain ⟨S,hs,least⟩ := Finset.exists_min_image W Finset.card ⟨A,wa⟩
    have parts := mem_filter.mp hs
    have sub := mem_powerset.mp parts.1
    have minimal (T : Finset (Fin m)) (h : T ⊂ S) : (∑ i ∈ T, w i) < p := by
      by_contra! win
      have member : T ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (h.subset.trans sub),win⟩
      exact (Finset.card_lt_card h).not_ge (least T member)
    have three : S.card ≤ 3 := by
      by_contra! high
      exact four ⟨S,by omega,parts.2,minimal⟩
    let y (i : Fin m) := decide (i ∈ S)
    have filter : univ.filter (fun i : Fin m => i ∈ S) = S := by ext; simp
    refine ⟨y,?_,?_,?_⟩
    · intro i
      by_cases h : i ∈ S
      · have hit := (mem_filter.mp (sub h)).2
        simp [y,h,hit]
      · simp [y,h]
    · simpa [y,← Finset.sum_filter,filter] using three
    · simpa only [y,decide_eq_true_eq,← Finset.sum_filter,filter] using parts.2
  · exact reciprocal 3 (by decide) m w ht


/-- Splitting one Bernoulli coordinate into two independent coordinates
preserves the lower bound if the two probabilities with exactly one selected
sum to at least one. The merged lower bound supplies the two extreme terms. -/
theorem split_of_middle_sum {m : ℕ} (w : Fin m → ℝ) (a b p : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1/2)
    (merged : p ≤ probAboveMean (m+1) (Fin.cons (a+b) w) p)
    (middle : 1 ≤ tailAt p w (p-a) + tailAt p w (p-b)) :
    p ≤ probAboveMean (m+2) (Fin.cons a (Fin.cons b w)) p := by
  rw [target_tail, tailAt_split] at merged ⊢
  simp only [Fin.cons_succ, Fin.cons_zero] at merged ⊢
  rw [tailAt_split,tailAt_split]
  simp only [Fin.cons_succ, Fin.cons_zero,sub_sub]
  have gain : 0 ≤ (1-p)*(1-2*p)*tailAt p w p :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (tailAt_nonneg w hp (by linarith) p)
  nlinarith only [gain,mul_le_mul_of_nonneg_left merged hp,
    mul_le_mul_of_nonneg_left middle (mul_nonneg hp (show 0 ≤ 1-p by linarith))]

/-- In a dimension-minimal counterexample, every pair violates the displayed
second-moment bound. This criterion also applies to pairs that miss the quota. -/
theorem split_of_pair_moment {m : ℕ} (a b p : ℝ) (w : Fin m → ℝ)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1/3) (htotal : a+b+(∑ i, w i) = 1) (hab : 0 < a+b)
    (hspread : p*(1-p)*((a+b)^2+∑ i, (w i)^2) ≤ a*b)
    (merged : p ≤ probAboveMean (m+1) (Fin.cons (a+b) w) p) :
    p ≤ probAboveMean (m+2) (Fin.cons a (Fin.cons b w)) p := by
  classical
  let Q (t : ℝ) : ℝ := average p (fun x => if t ≤ load w x then 1 else 0)
  have hp' : p ≤ 1 := by linarith
  obtain ⟨hmean,hvar⟩ := moments m w p
  have hs : 0 < (a-p*(a+b))+(b-p*(a+b)) := by
    nlinarith only [mul_pos (show 0 < 1-2*p by linarith) hab]
  have hvs : 0 ≤ p*(1-p)*∑ i, (w i)^2 := (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  have hprod : 0 ≤ (a-p*(a+b))*(b-p*(a+b)) := by nlinarith only [hvs,hspread]
  have ha : 0 ≤ a-p*(a+b) := by
    by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hn (by linarith))
  have hb : 0 ≤ b-p*(a+b) := by
    by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (by linarith) hn)
  have hh := paired_tails p hp hp' (centered w p) hmean (a-p*(a+b)) (b-p*(a+b)) ha hb hs
    (by rw [hvar]; nlinarith only [hspread])
  have eq_tail (c : ℝ) : average p (fun x => if -(c-p*(a+b)) ≤ centered w p x then 1 else 0) =
      Q (p-c) := by
    apply avg_ext
    intro x
    have heq : -(c-p*(a+b)) ≤ centered w p x ↔ p-c ≤ load w x := by
      unfold centered
      rw [show (∑ i, w i) = 1-(a+b) by linarith]
      constructor <;> intro h <;> linarith
    simp only [heq]
  rw [eq_tail, eq_tail] at hh
  exact split_of_middle_sum w a b p hp (by linarith) merged hh

end WeightedBernoulli.Threshold
