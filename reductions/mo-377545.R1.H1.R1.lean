import OMAReductions.R_mo_377545_R1

/-!
The circle calculation below uses the real universal cover. A lifted
cubical loop of degree at least two is constant on the boundary, so
linear interpolation upstairs contracts it relative to the boundary.

The remaining inputs are low-degree connectivity and degree, the two
Hopf fibrations, and the known torsion in higher groups of S³ and S⁵.
For S² the Hopf fibration induces an isomorphism in degree at least 3.
For S⁴ the quaternionic Hopf fibration surjects onto the homotopy
group of S³ one degree lower, because the fiber inclusion is null.
https://doi.org/10.4310/HHA.2016.v18.n2.a18
-/

namespace OMA.R_mo_377545_R1_H1_R1

open OMA.S_mo_377545
open scoped Topology unitInterval

-- Below the sphere dimension the group is trivial. On the diagonal
-- the degree gives an infinite cyclic group, with Nat.card equal to zero.
def H1 : Prop :=
  ∀ (n k : ℕ) (x : Sphere n), 2 ≤ n → n ≤ 5 → k+1 ≤ n →
    Nat.card (HomotopyGroup.Pi (k+1) (Sphere n) x) = if k+1 < n then 1 else 0

def H2 : Prop :=
  ∀ (n k : ℕ) (x : Sphere n), (n = 3 ∨ n = 5) → n < k+1 →
    let c := Nat.card (HomotopyGroup.Pi (k+1) (Sphere n) x)
    2 ∣ c ∨ 3 ∣ c

def H3 : Prop :=
  (∀ (k : ℕ) (x : Sphere 2), 2 < k+1 → ∃ y : Sphere 3,
    Nonempty (HomotopyGroup.Pi (k+1) (Sphere 2) x ≃ HomotopyGroup.Pi (k+1) (Sphere 3) y)) ∧
  (∀ (k : ℕ) (x : Sphere 4), 4 < k+1 → ∃ y : Sphere 3,
    ∃ f : HomotopyGroup.Pi (k+1) (Sphere 4) x →* HomotopyGroup.Pi (k-1+1) (Sphere 3) y,
      Function.Surjective f)

lemma circle_cover : ∃ p : ℝ → Sphere 1,
    IsAddQuotientCoveringMap p (AddSubgroup.zmultiples (1 : ℝ)) := by
  let v := Complex.orthonormalBasisOneI.repr
  let h : Circle ≃ₜ Sphere 1 := v.toHomeomorph.subtype (fun z => by
    change z ∈ Metric.sphere (0 : ℂ) 1 ↔ v z ∈ Metric.sphere 0 1
    simp)
  exact ⟨_, (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).homeomorph_comp
    ((AddCircle.homeomorphCircle one_ne_zero).trans h)⟩

lemma lift_constant_boundary {X : Type*} [TopologicalSpace X] {p : ℝ → X}
    (cov : IsCoveringMap p) {N : Type*} [Nontrivial N] [DecidableEq N]
    {x : X} (f : GenLoop N X x) (F : C(N → I, ℝ)) (lift : ∀ v, p (F v) = f v)
    (v : N → I) (hv : v ∈ Cube.boundary N) : F v = F 0 := by
  have face (i : N) (u w : N → I) (hu : u i = 0 ∨ u i = 1) (hw : u i = w i) :
      F u = F w := by
    let put := fun a : N → I => Function.update a i (u i)
    have pinned (a : N → I) : p (F (put a)) = x :=
      (lift _).trans (GenLoop.boundary f _ ⟨i, by simpa [put] using hu⟩)
    have hc : Continuous (fun a => F (put a)) :=
      F.continuous.comp (continuous_id.update i continuous_const)
    have eqv := cov.const_of_comp hc (fun a b => (pinned a).trans (pinned b).symm) u w
    have fixed : Function.update w i (u i) = w := Function.update_eq_self_iff.mpr hw
    simpa only [put, Function.update_eq_self, fixed] using eqv
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hji⟩ := exists_ne i
  let w : N → I := Function.update 0 i (v i)
  have hj : w j = 0 := by simp [w, hji]
  exact (face i v w hi (by simp [w])).trans (face j w 0 (.inl hj) hj)

lemma real_cover_null {X : Type*} [TopologicalSpace X] {p : ℝ → X}
    (cov : IsCoveringMap p) {N : Type*} [Nontrivial N] [DecidableEq N]
    {x : X} (e : ℝ) (he : p e = x) (f : GenLoop N X x) : GenLoop.Homotopic f GenLoop.const := by
  have zero : f 0 = x := GenLoop.boundary f _ ⟨Classical.arbitrary N, Or.inl rfl⟩
  let H : C(I × (N → I), X) := ⟨fun a => f (fun i => a.1 * a.2 i),
    f.1.continuous.comp (continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd))⟩
  let c : C(N → I, ℝ) := .const _ e
  have h0 (a : N → I) : H (0, a) = p (c a) := by
    change f (fun i => 0 * a i) = p e
    simp only [zero_mul]
    exact zero.trans he.symm
  let lifted := cov.liftHomotopy H c h0
  let F : C(N → I, ℝ) := ⟨fun a => lifted (1,a), lifted.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have lift (a : N → I) : p (F a) = f a := by
    simpa [F, lifted, Function.comp_def, H] using congr_fun (cov.liftHomotopy_lifts H c h0) (1,a)
  refine ⟨{ toFun := fun a => p ((1-(a.1 : ℝ))*F a.2 + (a.1 : ℝ)*F 0)
            continuous_toFun := cov.continuous.comp (by fun_prop)
            map_zero_left := fun a => by simpa using lift a
            map_one_left := fun a => by simpa using (lift 0).trans zero
            prop' := ?_ }⟩
  intro t a ha
  change p ((1-(t : ℝ))*F a + (t : ℝ)*F 0) = f a
  rw [lift_constant_boundary cov f F lift a ha]
  ring_nf
  exact (lift 0).trans (zero.trans (GenLoop.boundary f a ha).symm)

lemma circle_card (k : ℕ) (x : Sphere 1) :
    Nat.card (HomotopyGroup.Pi (k+1) (Sphere 1) x) = if k = 0 then 0 else 1 := by
  obtain ⟨p, hp⟩ := circle_cover
  obtain ⟨e, he⟩ := hp.toIsQuotientMap.surjective x
  cases k with
  | zero =>
    let deck := hp.fundamentalGroupEquiv (x := x) ⟨e, he⟩
    let iso := (HomotopyGroup.pi1EquivFundamentalGroup (X := Sphere 1) (x := x)).trans deck.toEquiv
    have inj : Function.Injective (fun z : ℤ =>
        (⟨(z : ℝ), ⟨z, by simp⟩⟩ : AddSubgroup.zmultiples (1 : ℝ))) :=
      fun a b h => Int.cast_injective (congrArg Subtype.val h)
    let _ : Infinite (AddSubgroup.zmultiples (1 : ℝ)) := Infinite.of_injective _ inj
    rw [Nat.card_congr (iso.trans MulOpposite.opEquiv.symm)]
    exact @Nat.card_eq_zero_of_infinite (AddSubgroup.zmultiples (1 : ℝ)) _
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false]
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, inferInstance⟩
    intro a b
    induction a using Quotient.inductionOn with
    | _ f =>
      induction b using Quotient.inductionOn with
      | _ g =>
        exact (Quotient.sound (real_cover_null hp.isCoveringMap e he f)).trans
          (Quotient.sound (real_cover_null hp.isCoveringMap e he g)).symm

theorem main : H1 → H2 → H3 → OMA.R_mo_377545_R1.H1 := by
  intro small odd hopf n k x hn hn' c
  by_cases one : n = 1
  · subst n
    change Nat.card _ = 1 ∨ 2 ∣ Nat.card _ ∨ 3 ∣ Nat.card _
    rw [circle_card k x]
    split <;> simp
  have hn2 : 2 ≤ n := by omega
  by_cases low : k+1 ≤ n
  · have h := small n k x hn2 hn' low
    change c = _ at h
    rw [h]
    split <;> simp
  by_cases od : n = 3 ∨ n = 5
  · exact Or.inr (odd n k x od (by omega))
  rcases (show n = 2 ∨ n = 4 by omega) with rfl | rfl
  · obtain ⟨y, ⟨equiv⟩⟩ := hopf.1 k x (by omega)
    have card : c = _ := Nat.card_congr equiv
    rw [card]
    by_cases diagonal : k+1 ≤ 3
    · have h := small 3 k y (by decide) (by decide) diagonal
      rw [h, if_neg (by omega)]
      simp
    · exact Or.inr (odd 3 k y (Or.inl rfl) (by omega))
  · obtain ⟨y, f, surj⟩ := hopf.2 k x (by omega)
    have divis := Subgroup.card_dvd_of_surjective f surj
    rcases odd 3 (k-1) y (Or.inl rfl) (by omega) with h | h
    · exact Or.inr (Or.inl (h.trans divis))
    · exact Or.inr (Or.inr (h.trans divis))

end OMA.R_mo_377545_R1_H1_R1
