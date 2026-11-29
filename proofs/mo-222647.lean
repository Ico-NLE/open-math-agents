import OMAStatements.S_mo_222647

-- Partition-of-unity argument from Fabio's answer on MathOverflow.
-- https://mathoverflow.net/a/232375

namespace OMA.S_mo_222647

open Set TopologicalSpace
open scoped ContDiff Manifold

private def extensionValues {n m : ℕ} {U : Set (E n)} (f : U → E m)
    (x : E n) : Set (E m) :=
  {v | ∀ hx : x ∈ U, v = f ⟨x, hx⟩}

private lemma convex_extensionValues {n m : ℕ} {U : Set (E n)}
    (f : U → E m) (x : E n) : Convex ℝ (extensionValues f x) := by
  by_cases hx : x ∈ U
  · have heq : extensionValues f x = {f ⟨x, hx⟩} := by
      ext v
      exact ⟨fun hv => hv hx, fun hv _ => hv⟩
    rw [heq]
    exact convex_singleton _
  · have heq : extensionValues f x = univ := by
      ext v
      exact ⟨fun _ => mem_univ _, fun _ hy => (hx hy).elim⟩
    rw [heq]
    exact convex_univ

private lemma continuous_extension {n m : ℕ} {U : Set (E n)} {f : U → E m}
    (h : HasLocalContExt U f) : HasNbhdContExt U f := by
  classical
  choose V hOpen hMem F hCont hAgree using fun x : U => h x x.property
  let W : Set (E n) := ⋃ x, V x
  have hUW : U ⊆ W := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local
    (t := fun x : W => extensionValues f x) (fun x => convex_extensionValues f x) (by
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
      let N : Set W := Subtype.val ⁻¹' V i
      refine ⟨N, ((hOpen i).preimage continuous_subtype_val).mem_nhds hi, F i ∘ Subtype.val,
        (hCont i).comp continuous_subtype_val.continuousOn (fun _ hy => hy), ?_⟩
      exact fun y hy hyU => hAgree i ⟨y, hyU⟩ hy)
  let G : E n → E m := Function.extend Subtype.val g 0
  refine ⟨W, isOpen_iUnion hOpen, hUW, G, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (G ∘ (Subtype.val : W → E n))
    rw [Function.extend_comp Subtype.val_injective]
    exact g.continuous
  · intro x
    let y : W := ⟨x, hUW x.property⟩
    exact (Subtype.val_injective.extend_apply g 0 y).trans (hg y x.property)

private lemma smooth_extension {n m : ℕ} {U : Set (E n)} {f : U → E m}
    (h : IsSmooth U f) : HasNbhdSmoothExt U f := by
  classical
  choose V hOpen hMem F hSmooth hAgree using fun x : U => h x x.property
  let W : Opens (E n) := ⟨⋃ x, V x, isOpen_iUnion hOpen⟩
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  have hUW : U ⊆ (W : Set (E n)) := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E n)
    (n := ⊤) (t := fun x : W => extensionValues f x) (fun x => convex_extensionValues f x) (by
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
      let N : Set W := Subtype.val ⁻¹' V i
      refine ⟨N, ((hOpen i).preimage continuous_subtype_val).mem_nhds hi, F i ∘ Subtype.val,
        (hSmooth i).contMDiffOn.comp contMDiff_subtype_val.contMDiffOn (fun _ hy => hy), ?_⟩
      exact fun y hy hyU => hAgree i ⟨y, hyU⟩ hy)
  let G : E n → E m := Function.extend Subtype.val g 0
  refine ⟨W, W.isOpen, hUW, G, ?_, ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ContMDiffAt.contDiffAt
    let y : W := ⟨x, hx⟩
    apply (contMDiffAt_subtype_iff (U := W) (x := y)).mp
    change ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (G ∘ (Subtype.val : W → E n)) y
    rw [Function.extend_comp Subtype.val_injective]
    exact g.contMDiff.contMDiffAt
  · intro x
    let y : W := ⟨x, hUW x.property⟩
    exact (Subtype.val_injective.extend_apply g 0 y).trans (hg y x.property)

end OMA.S_mo_222647

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222647.main) := by
  rintro (⟨n, m, U, f, _, _, _, hLocal, hNoExt⟩ | ⟨n, m, U, f, hSmooth, hNoExt⟩ |
    ⟨n, m, U, f, hSmooth, hNoExt, _⟩)
  · exact hNoExt (OMA.S_mo_222647.continuous_extension hLocal)
  · exact hNoExt (OMA.S_mo_222647.smooth_extension hSmooth)
  · exact hNoExt (OMA.S_mo_222647.smooth_extension hSmooth)
