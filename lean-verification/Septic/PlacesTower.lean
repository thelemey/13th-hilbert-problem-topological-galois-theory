import Septic.PlacesOriginal
import Septic.AlgebraicTransport

/-! Записка 59. §1. Совместимость с определением допустимой башни из записки 39. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω]

theorem adjoin_step (t : Set Ω) (D : Argument k K) {z : Ω} (ha : IsAlgebraic D.val z) :
    Step ((adjoin K t).restrictScalars k) ((adjoin K (insert z t)).restrictScalars k) := by
  let j := IsScalarTower.toAlgHom k K Ω
  let B := D.val.map j
  have hb : B ≤ (adjoin K t).restrictScalars k := by
    rintro _ ⟨a,_,rfl⟩
    exact (adjoin K t).algebraMap_mem a
  have ht : Algebra.trdeg k B < 3 := by
    rw [← (equivMap D.val j).trdeg_eq]
    exact D.property
  have hz : IsAlgebraic B z :=
    transport_algebraic (RingHom.id Ω)
      (fun a : D.val => algebraic_mem_of (show j a.val ∈ B from ⟨_,a.property,rfl⟩)) ha
  refine ⟨B,hb,ht,z,hz,?_⟩
  let R := (adjoin K t).restrictScalars k ⊔ k⟮z⟯
  apply le_antisymm
  · intro a ha'
    change a ∈ adjoin K (insert z t) at ha'
    change a ∈ R
    induction ha' using adjoin_induction with
    | mem a h =>
      rcases Set.mem_insert_iff.mp h with rfl|h
      · exact (show k⟮_⟯ ≤ R from le_sup_right) (mem_adjoin_simple_self _ _)
      exact (show (adjoin K t).restrictScalars k ≤ R from le_sup_left) (subset_adjoin K _ h)
    | algebraMap a =>
      exact (show (adjoin K t).restrictScalars k ≤ R from le_sup_left) ((adjoin K t).algebraMap_mem a)
    | add _ _ _ _ h g => exact add_mem h g
    | inv _ _ h => exact inv_mem h
    | mul _ _ _ _ h g => exact mul_mem h g
  exact sup_le (fun _ h => adjoin.mono K t _ (Set.subset_insert z t) h)
    (adjoin_simple_le_iff.mpr (subset_adjoin K _ (Set.mem_insert _ _)))

theorem Original.tower {E : IntermediateField K Ω} (h : Original k E) :
    Tower ((⊥ : IntermediateField K Ω).restrictScalars k) (E.restrictScalars k) := by
  obtain ⟨t,ht,hu,rfl⟩ := h
  induction t,ht using Set.Finite.induction_on with
  | empty => rw [adjoin_empty];exact .refl
  | @insert a t _ _ ih =>
    obtain ⟨D,hD⟩ := Set.mem_iUnion.mp (hu (Set.mem_insert _ _))
    exact (ih ((Set.subset_insert _ _).trans hu)).snoc (adjoin_step t D hD)

end Septic.Places
