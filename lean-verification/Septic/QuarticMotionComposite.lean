import Septic.Stage
import Septic.SepticGroup
import Septic.QuarticMotionConjugate

/-! Записка 62. §1. Из условия пересечения к действию на композите и к инъективности выходов. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open IntermediateField
variable {K E : IntermediateField k M} {L : IntermediateField K M} {a b z u v : M}

theorem realize_composite [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L)
    (hρ : ∀ g i, ρ g (y i) = y (g • i)) (he : K ≤ E)
    (hi : E ⊓ L.restrictScalars k = K) (hm : E ⊔ L.restrictScalars k = ⊤) :
    Realizes E (L.val ∘ y) := by
  obtain ⟨π,hπ⟩ := stage_action ρ y hρ he hi
  let S := stageField L E
  have ht : S.restrictScalars k = ⊤ := (stageField_eq L E).trans hm
  let j := AlgEquiv.ofBijective S.val ⟨S.val.injective,fun t =>
    ⟨⟨t,show t ∈ S.restrictScalars k from ht.symm ▸ mem_top⟩,rfl⟩⟩
  intro g
  refine ⟨(j.symm.trans (π g)).trans j,fun i => ?_⟩
  change j (π g (j.symm (j (stageValue L E (y i))))) = j (stageValue L E (y (g • i)))
  rw [AlgEquiv.symm_apply_apply,hπ]

theorem realize_outputs (hr : Realizes E x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E) :
    Realizes k (values x (quartic u v w)) := by
  intro g
  obtain ⟨σ,hσ⟩ := hr g
  have fix (m : M) (h : m ∈ E) : σ m = m := σ.commutes ⟨m,h⟩
  refine ⟨σ.restrictScalars k,fun i => ?_⟩
  change σ (eval (x i) (quartic u v w)) = eval (x (g • i)) (quartic u v w)
  simp [quartic,poly,hσ,fix u hu,fix v hv,fix w hw]

theorem distinct_outputs (hr : Realizes k (values x (quartic u v w))) (hx : Function.Injective x) :
    Function.Injective (values x (quartic u v w)) := by
  let y := values x (quartic u v w)
  have ht : MulAction.IsMultiplyPretransitive A7 Label 2 := by
    letI := AlternatingGroup.isMultiplyPretransitive Label
    exact MulAction.isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  have hd := quartic_degree u v w
  intro i j hij
  by_contra hn
  obtain ⟨l,hl⟩ := two_values hx (P:=quartic u v w) (by omega) (by omega) i
  have hli : i ≠ l := fun h => hl (congrArg y h.symm)
  obtain ⟨g,hg,hg'⟩ := MulAction.is_two_pretransitive_iff.mp ht hn hli
  obtain ⟨σ,hσ⟩ := hr g
  have hh := congrArg σ hij
  rw [hσ,hσ,hg,hg'] at hh
  exact hl hh.symm

end Septic.QuarticMotion
