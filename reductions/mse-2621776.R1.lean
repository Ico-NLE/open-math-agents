import OMAStatements.S_mse_2621776

-- Credit: @Ico-NLE

namespace OMA.R_mse_2621776_R1

open Finset OMA.S_mse_2621776

/-- Mahler's lower bound from Theorem 8 of On the approximation of logarithms of algebraic numbers.
https://content.ems.press/assets/public/full-texts/books/252/chapters/online-pdf/252-chapter-4985.pdf -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : ℤ,
    1 / (n : ℝ) ^ (40 * n) < |Real.exp (n : ℝ) - (z : ℝ)|

/-- The integer quotients from the factorial sums change parity arbitrarily far out. -/
def H2 : Prop :=
  let digit := fun n : ℕ =>
    let m := 80 * n
    let q := m.factorial
    let p := ∑ k ∈ range m, q / k.factorial
    (p ^ n / q ^ n) % 2
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ digit n ≠ digit (n + 1)

lemma sum_div_factorial (m : ℕ) :
    ((∑ k ∈ range m, m.factorial / k.factorial : ℕ) : ℝ) / m.factorial =
      ∑ k ∈ range m, (1 : ℝ) / k.factorial := by
  rw [Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro k hk
  have hdiv := Nat.factorial_dvd_factorial (mem_range.mp hk).le
  rw [Nat.cast_div hdiv (by positivity : (k.factorial : ℝ) ≠ 0)]
  field_simp [Nat.factorial_ne_zero]

lemma factorial_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℝ) * 3 ^ n) / ((80 * n).factorial : ℝ) ≤ 1 / (n : ℝ) ^ (40 * n) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have h2 : (2 : ℝ) ≤ 2 ^ n := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
  have hnumerator : 2 * (n : ℝ) * 3 ^ n ≤ 40 ^ (40 * n) := by
    calc
      2 * (n : ℝ) * 3 ^ n ≤ (2 : ℝ) ^ n * 2 ^ n * 3 ^ n := by gcongr
      _ = (12 : ℝ) ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (40 : ℝ) ^ n := by gcongr; norm_num
      _ ≤ 40 ^ (40 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfactorial : ((40 * n : ℕ) : ℝ) ^ (40 * n) ≤ ((80 * n).factorial : ℝ) := by
    have h : (40 * n).factorial * (40 * n + 1) ^ (40 * n) ≤ (80 * n).factorial := by
      simpa only [show 40 * n + 40 * n = 80 * n by omega] using
        Nat.factorial_mul_pow_le_factorial (m := 40 * n) (n := 40 * n)
    exact_mod_cast (calc
      (40 * n) ^ (40 * n) ≤ (40 * n + 1) ^ (40 * n) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (40 * n).factorial * (40 * n + 1) ^ (40 * n) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ (80 * n).factorial := h)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    2 * (n : ℝ) * 3 ^ n * (n : ℝ) ^ (40 * n) ≤ 40 ^ (40 * n) * (n : ℝ) ^ (40 * n) := by
      gcongr
    _ = ((40 * n : ℕ) : ℝ) ^ (40 * n) := by rw [← mul_pow]; push_cast; rfl
    _ ≤ ((80 * n).factorial : ℝ) := hfactorial

/-- The Taylor error is too small to cross the integer immediately below the exponential. -/
lemma floor_from_factorials {n : ℕ} (hn : 1 ≤ n)
    (hsep : ∀ z : ℤ, 1 / (n : ℝ) ^ (40 * n) < |Real.exp (n : ℝ) - (z : ℝ)|) :
    a n = (∑ k ∈ range (80 * n), (80 * n).factorial / k.factorial) ^ n /
      ((80 * n).factorial) ^ n := by
  let m := 80 * n
  let s : ℝ := ∑ k ∈ range m, 1 / (k.factorial : ℝ)
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ Real.exp 1 := by
    simpa [s, m] using Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) (80 * n)
  have hm : 0 < m := by dsimp [m]; omega
  have htail : Real.exp 1 - s ≤ 2 / (m.factorial : ℝ) := by
    have ht := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) hm
    simp only [abs_one, one_pow, one_mul, Nat.cast_succ] at ht
    change |Real.exp 1 - s| ≤ ((m : ℝ) + 1) / (m.factorial * (m : ℝ)) at ht
    rw [abs_of_nonneg (sub_nonneg.mpr hs₁)] at ht
    refine ht.trans ?_
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (m.factorial : ℝ) by positivity)]
  have hpow : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    simp [← Real.exp_nat_mul]
  have hs_pow : s ^ n ≤ Real.exp (n : ℝ) := hpow ▸ pow_le_pow_left₀ hs₀ hs₁ _
  have herr : Real.exp (n : ℝ) - s ^ n ≤ 1 / (n : ℝ) ^ (40 * n) := by
    rw [hpow]
    have ht := abs_pow_sub_pow_le (Real.exp 1) s n
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs₀ hs₁ _)),
      abs_of_nonneg (sub_nonneg.mpr hs₁), abs_of_pos (Real.exp_pos _), abs_of_nonneg hs₀,
      max_eq_left hs₁] at ht
    refine ht.trans ?_
    calc
      (Real.exp 1 - s) * (n : ℝ) * Real.exp 1 ^ (n - 1) ≤
          (2 / (m.factorial : ℝ)) * (n : ℝ) * (3 : ℝ) ^ n := by
        gcongr
        exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      _ = (2 * (n : ℝ) * 3 ^ n) / ((80 * n).factorial : ℝ) := by dsimp [m]; ring
      _ ≤ 1 / (n : ℝ) ^ (40 * n) := factorial_bound hn
  have hfloor : ⌊s ^ n⌋₊ = a n := by
    apply le_antisymm (Nat.floor_mono hs_pow)
    by_contra! h
    have hlow : s ^ n < (a n : ℝ) := (Nat.floor_lt (by positivity)).mp h
    have hhigh : (a n : ℝ) ≤ Real.exp (n : ℝ) := Nat.floor_le (Real.exp_nonneg _)
    have hsep' := hsep (a n : ℤ)
    push_cast at hsep'
    rw [abs_of_nonneg (sub_nonneg.mpr hhigh)] at hsep'
    linarith
  rw [← hfloor, show s = _ from (sum_div_factorial m).symm, div_pow, ← Nat.cast_pow, ← Nat.cast_pow,
    Nat.floor_div_natCast, Nat.floor_natCast]

theorem main : H1 → H2 → type_of% @OMA.S_mse_2621776.main := by
  rintro ⟨N, hN⟩ hswitch
  have hs : ∀ B : ℕ, ∃ n : ℕ, B < n ∧ a n % 2 ≠ a (n + 1) % 2 := by
    intro B
    obtain ⟨n, hn, hne⟩ := hswitch (max N (B + 1))
    refine ⟨n, lt_of_lt_of_le (Nat.lt_succ_self B) ((le_max_right _ _).trans hn), ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le B)).trans ((le_max_right _ _).trans hn)
    rw [floor_from_factorials hn1 (hN n hnN),
      floor_from_factorials (hn1.trans (Nat.le_succ _)) (hN (n + 1) (hnN.trans (Nat.le_succ _)))]
    exact hne
  constructor <;> rw [Set.infinite_iff_exists_gt] <;> intro B <;> obtain ⟨n, hn, hne⟩ := hs B
  · by_cases hodd : Odd (a n)
    · exact ⟨n, hodd, hn⟩
    · refine ⟨n + 1, Nat.odd_iff.mpr ?_, by omega⟩
      have := Nat.even_iff.mp ((Nat.not_odd_iff_even).mp hodd)
      omega
  · by_cases heven : Even (a n)
    · exact ⟨n, heven, hn⟩
    · refine ⟨n + 1, Nat.even_iff.mpr ?_, by omega⟩
      have := Nat.odd_iff.mp ((Nat.not_even_iff_odd).mp heven)
      omega

end OMA.R_mse_2621776_R1
