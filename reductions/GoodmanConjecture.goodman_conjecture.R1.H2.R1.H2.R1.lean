import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1

/-!
# The exceptional bivalent quintic and the remaining polynomial degrees

In degree five only the cubic coefficient of a bivalent polynomial can still
require an estimate. Higher bivalent degrees start at six. Other valencies
retain the degree threshold established by the previous reduction.
-/

open GoodmanConjecture

namespace OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1_H2_R1

/-- The cubic coefficient of a bivalent quintic. -/
def H1 : Prop :=
  ∀ (P : Polynomial ℂ), P.natDegree = 5 → P.coeff 0 = 0 → IsPValent P.eval 2 →
    ‖P.coeff 3‖ ≤ 5*‖P.coeff 1‖ + 4*‖P.coeff 2‖

/-- The bivalent coefficient problem starts at degree six after the quintic
case. For larger valencies the degree is at least three above the valence. -/
def H2 : Prop :=
  ∀ (P : Polynomial ℂ) (p n : ℕ), 2 ≤ p → p+3 ≤ P.natDegree → 6 ≤ P.natDegree →
    p < n → n ≤ P.natDegree → P.coeff 0 = 0 → IsPValent P.eval p →
    ‖GoodmanConjecture.coeff P.eval n‖ ≤ goodmanBound P.eval p n

theorem main : H1 → H2 → OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1.H2 := by
  intro hFive hHigh P p n hp hn hd hm hspecial hz hup hex
  have hv : IsPValent P.eval p :=
    ⟨by omega, (AnalyticOn.eval_polynomial P).mono (Set.subset_univ _), hup, hex⟩
  have hb : ‖GoodmanConjecture.coeff P.eval n‖ ≤ goodmanBound P.eval p n := by
    by_cases h : 6 ≤ P.natDegree
    · exact hHigh P p n hp hd h hn hm hz hv
    · have hp2 : p = 2 := by omega
      subst p
      have h5 : P.natDegree = 5 := by omega
      obtain ⟨rfl, _⟩ := hspecial rfl h5
      have hI : Finset.Icc 1 2 = ({1,2}:Finset ℕ) := by decide
      simp only [goodmanBound, OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1.taylor_coeff_eval,hI]
      norm_num [Nat.factorial,Finset.sum_insert,Finset.sum_singleton]
      exact hFive P h5 hz hv
  simpa only [goodmanBound, OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1.taylor_coeff_eval] using hb

end OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1_H2_R1
