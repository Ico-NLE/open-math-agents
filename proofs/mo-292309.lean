import OMAStatements.S_mo_292309
import Mathlib

/-!
# A sharp trace inequality for products of Hermitian matrices

This proves the MathOverflow 292309 bound for every positive integer exponent.
The argument uses trace Cauchy–Schwarz on two halves of a word in the matrices.
-/

namespace Mo292309

open Matrix

variable {n : ℕ}

private theorem trace_adjoint_mul_nonneg (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (Xᴴ * X).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    rw [neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem trace_mul_le_mean (X Y : Matrix (Fin n) (Fin n) ℂ) :
    2 * (X * Y).trace.re ≤ (Xᴴ * X).trace.re + (Yᴴ * Y).trace.re := by
  have h := trace_adjoint_mul_nonneg (Xᴴ - Y)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, sub_mul, mul_sub,
    mul_sub] at h
  simp only [Matrix.trace_sub, Complex.sub_re] at h
  rw [show (X * Xᴴ).trace = (Xᴴ * X).trace from Matrix.trace_mul_comm _ _,
    ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose] at h
  simp only [Complex.star_def, Complex.conj_re] at h
  linarith

private def wordProduct (F : Bool → Matrix (Fin n) (Fin n) ℂ) (w : List Bool) :
    Matrix (Fin n) (Fin n) ℂ := (w.map F).prod

private theorem wordProduct_append (F : Bool → Matrix (Fin n) (Fin n) ℂ) (w v : List Bool) :
    wordProduct F (w ++ v) = wordProduct F w * wordProduct F v := by
  simp [wordProduct]

private theorem wordProduct_reverse {F : Bool → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ b, (F b).IsHermitian) (w : List Bool) :
    wordProduct F w.reverse = (wordProduct F w)ᴴ := by
  induction w with
  | nil => simp [wordProduct]
  | cons b w ih =>
    rw [List.reverse_cons, wordProduct_append, ih]
    simp [wordProduct, Matrix.conjTranspose_mul, (hF b).eq]

private theorem wordProduct_replicate (F : Bool → Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (b : Bool) :
    wordProduct F (List.replicate m b) = F b ^ m := by
  simp [wordProduct]

private theorem wordTrace_rotate (F : Bool → Matrix (Fin n) (Fin n) ℂ) (w v : List Bool) :
    (wordProduct F (w ++ v)).trace.re = (wordProduct F (v ++ w)).trace.re := by
  rw [wordProduct_append, wordProduct_append, Matrix.trace_mul_comm]

/-- A maximum over all words of length `2 * k` is achieved by a constant word.
Reflecting a half-word across its initial boundary doubles its constant prefix.
Working with real parts lets the trace inequality use the arithmetic mean directly. -/
private theorem wordTrace_le_max {F : Bool → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ b, (F b).IsHermitian) {k : ℕ} (hk : 0 < k) {w : List Bool}
    (hw : w.length = 2 * k) :
    (wordProduct F w).trace.re ≤ max ((F false) ^ (2 * k)).trace.re
      ((F true) ^ (2 * k)).trace.re := by
  classical
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin (2 * k) → Bool))
    (fun v => (wordProduct F (List.ofFn v)).trace.re) Finset.univ_nonempty
  let m := (wordProduct F (List.ofFn v)).trace.re
  have bound (u : List Bool) (hu : u.length = 2 * k) :
      (wordProduct F u).trace.re ≤ m := by
    rw [← List.ofFn_get u, List.ofFn_congr hu]
    exact hv _ (Finset.mem_univ _)
  have reflect (u v : List Bool) (hu : u.length = k) (hv : v.length = k)
      (hm : (wordProduct F (u ++ v)).trace.re = m) :
      (wordProduct F (u.reverse ++ u)).trace.re = m := by
    have h₁ := bound (u.reverse ++ u) (by simp [hu, two_mul])
    have h₂ := bound (v.reverse ++ v) (by simp [hv, two_mul])
    have h₃ := trace_mul_le_mean (wordProduct F u) (wordProduct F v)
    rw [← wordProduct_append, hm, ← wordProduct_reverse hF, ← wordProduct_reverse hF,
      ← wordProduct_append, ← wordProduct_append] at h₃
    linarith
  have base : ∃ (b : Bool) (u : List Bool),
      (List.replicate 1 b ++ u).length = 2 * k ∧
        (wordProduct F (List.replicate 1 b ++ u)).trace.re = m := by
    have hlen : (List.ofFn v).length = 2 * k := List.length_ofFn
    have hm : (wordProduct F (List.ofFn v)).trace.re = m := rfl
    cases h : List.ofFn v with
    | nil => simp [h] at hlen; omega
    | cons b u => exact ⟨b, u, by simpa [h] using hlen, by simpa [h] using hm⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∃ u : List Bool,
      (List.replicate k b ++ u).length = 2 * k ∧
        (wordProduct F (List.replicate k b ++ u)).trace.re = m := by
    have prefixes (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
        ∃ (b : Bool) (u : List Bool), (List.replicate j b ++ u).length = 2 * k ∧
          (wordProduct F (List.replicate j b ++ u)).trace.re = m := by
      induction j, hj using Nat.le_induction with
      | base => exact base
      | succ j hj ih =>
        obtain ⟨b, s, hlen, hm⟩ := ih (by omega)
        let t := s.take (k - j)
        let u := List.replicate j b ++ t
        let v := s.drop (k - j)
        have hs : s.length = 2 * k - j := by simp at hlen; omega
        have ht : t.length = k - j := by simp [t, List.length_take, hs]; omega
        have hu : u.length = k := by simp [u, ht]; omega
        have hv : v.length = k := by simp [v, hs]; omega
        have huv : u ++ v = List.replicate j b ++ s := by
          simp [u, t, v, List.append_assoc, List.take_append_drop]
        have href := reflect u v hu hv (huv ▸ hm)
        have hu' : u.reverse ++ u = t.reverse ++ (List.replicate (j + j) b ++ t) := by
          simp only [u, List.reverse_append, List.reverse_replicate, List.replicate_add,
            List.append_assoc]
        rw [hu', wordTrace_rotate] at href
        have hsplit : j + j = (j + 1) + (j - 1) := by omega
        rw [hsplit, List.replicate_add, List.append_assoc, List.append_assoc] at href
        refine ⟨b, List.replicate (j - 1) b ++ (t ++ t.reverse), ?_, href⟩
        simp [ht]
        omega
    exact prefixes k hk le_rfl
  obtain ⟨u, hlen, hm⟩ := hb
  have hu : u.length = k := by simp at hlen; omega
  have hconst := reflect (List.replicate k b) u (by simp) hu hm
  simp only [List.reverse_replicate, ← List.replicate_add, wordProduct_replicate] at hconst
  rw [← two_mul] at hconst
  have hmmax : m ≤ max ((F false) ^ (2 * k)).trace.re ((F true) ^ (2 * k)).trace.re := by
    cases b
    · rw [← hconst]; exact le_max_left _ _
    · rw [← hconst]; exact le_max_right _ _
  exact (bound w hw).trans hmmax

private theorem trace_pow_le_max {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {k : ℕ} (hk : 0 < k) :
    ((A * B) ^ k).trace.re ≤ max (A ^ (2 * k)).trace.re (B ^ (2 * k)).trace.re := by
  let F : Bool → Matrix (Fin n) (Fin n) ℂ := fun b => if b then B else A
  let w : ℕ → List Bool := Nat.rec [] (fun _ w => false :: true :: w)
  have hlen (j : ℕ) : (w j).length = 2 * j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [w] at ih ⊢; omega
  have hprod (j : ℕ) : wordProduct F (w j) = (A * B) ^ j := by
    induction j with
    | zero => simp [w, wordProduct]
    | succ j ih =>
      change A * (B * wordProduct F (w j)) = _
      rw [← Matrix.mul_assoc, ih, pow_succ']
  have hb := wordTrace_le_max (F := F) (fun b => by cases b <;> simpa [F]) hk (hlen k)
  simpa [hprod, F] using hb

private theorem even_trace_nonneg {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (k : ℕ) : 0 ≤ (A ^ (2 * k)).trace.re := by
  simpa only [(hA.pow k).eq, ← pow_two, ← pow_mul, Nat.mul_comm k 2] using
    trace_adjoint_mul_nonneg (A ^ k)

private theorem trace_real_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (c • A).trace.re = c * A.trace.re := by
  simp [Matrix.trace_smul, Complex.real_smul]

private theorem hermitian_real_smul (c : ℝ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  change (c • A)ᴴ = c • A
  rw [Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- The sharp arithmetic-mean bound for any positive integer power. -/
theorem trace_pow_le {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) (hk : 0 < k) :
    ((A * B) ^ k).trace.re ≤ ((A ^ (2 * k)).trace.re + (B ^ (2 * k)).trace.re) / 2 := by
  let a := (A ^ (2 * k)).trace.re
  let b := (B ^ (2 * k)).trace.re
  have ha : 0 ≤ a := even_trace_nonneg hA k
  have hb : 0 ≤ b := even_trace_nonneg hB k
  change _ ≤ (a + b) / 2
  by_contra hn
  push Not at hn
  let ε := (((A * B) ^ k).trace.re - (a + b) / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hroot (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, 0 < r ∧ r ^ (2 * k) = x := by
    have hk' : (↑(2 * k) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
    refine ⟨x ^ (1 / (↑(2 * k) : ℝ)), Real.rpow_pos_of_pos hx _, ?_⟩
    rw [← Real.rpow_mul_natCast hx.le, one_div_mul_cancel hk', Real.rpow_one]
  obtain ⟨r, hr, hra⟩ := hroot (a + ε) (by linarith)
  obtain ⟨s, hs, hsb⟩ := hroot (b + ε) (by linarith)
  have h := trace_pow_le_max (hermitian_real_smul s hA) (hermitian_real_smul r hB) hk
  rw [smul_mul_smul_comm, smul_pow, smul_pow, smul_pow, trace_real_smul, trace_real_smul,
    trace_real_smul, hra, hsb] at h
  change (s * r) ^ k * ((A * B) ^ k).trace.re ≤ max ((b + ε) * a) ((a + ε) * b) at h
  let t := (s * r) ^ k
  have ht : 0 < t := pow_pos (mul_pos hs hr) _
  have ht_sq : t * t = (a + ε) * (b + ε) := by
    dsimp [t]
    rw [← pow_add, ← two_mul, mul_pow, hsb, hra, mul_comm]
  have htbound : t ≤ (a + b) / 2 + ε := by
    apply nonneg_le_nonneg_of_sq_le_sq (by linarith)
    nlinarith [sq_nonneg (a - b)]
  have hbest : max ((b + ε) * a) ((a + ε) * b) ≤ t * t := by
    rw [ht_sq]
    exact max_le (by nlinarith) (by nlinarith)
  have httrace : ((A * B) ^ k).trace.re ≤ t :=
    le_of_mul_le_mul_left (h.trans hbest) ht
  dsimp [ε] at htbound
  linarith

/-- Cyclicity and Hermiticity make the trace of the product power real. -/
theorem trace_pow_im_eq_zero {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    ((A * B) ^ k).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow,
    Matrix.conjTranspose_mul, hB.eq, hA.eq]
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ' (B * A), Matrix.mul_assoc, Matrix.trace_mul_comm B, ← mul_pow_mul A B k,
      Matrix.mul_assoc, ← pow_succ]

/-- Taking both matrices equal attains the bound. -/
theorem trace_pow_eq_self (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ((A * A) ^ k).trace.re = (A ^ (2 * k)).trace.re := by
  rw [← pow_two, ← pow_mul]

end Mo292309

theorem OMA.solution : type_of% @OMA.S_mo_292309.main := by
  intro n A B hA hB
  constructor
  · have h := Mo292309.trace_pow_le hA hB 1 (by decide)
    norm_num at h
    linarith
  · have h := Mo292309.trace_pow_le hA hB 2 (by decide)
    norm_num at h
    linarith
