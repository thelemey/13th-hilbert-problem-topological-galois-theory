import Septic.HassePermuting

/-! Записка 55. §2. Получение поля разложения в произвольном поле с семью маркированными корнями. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

theorem rootset {K : Type} [Field K] [Algebra K M] {s : K}
    (hy : RootLabels (algebraMap K M s) (algebraMap K M s) ((algebraMap K M s)^6) z) :
    (family s).rootSet M = Set.range z := by
  unfold family
  apply rootSet_septic
  rwa [map_pow]

theorem split {K : Type} [Field K] [Algebra K M] {s : K}
    (hy : RootLabels (algebraMap K M s) (algebraMap K M s) ((algebraMap K M s)^6) z)
    (hg : adjoin K (Set.range z) = ⊤) : IsSplittingField K M (family s) := by
  rw [isSplittingField_iff_intermediateField,rootset hy]
  refine ⟨?_,hg⟩
  apply (splits_id_iff_splits _).mp
  have he : (family s).map (algebraMap K M) = sevenPolynomial z := by
    rw [septic_product hy]
    simp [family,septic]
  rw [he,sevenPolynomial,pointsPolynomial]
  exact splits_prod _ fun i _ => splits_X_sub_C _

variable [CharP k 17] [IsAlgClosed k]
include ht

theorem labels [IsAlgClosed M] : ∃ z, RootLabels t t (t^6) z := by
  letI := charP_of_injective_algebraMap' k k⟮t⟯ 17
  let p := family (parameter k t)
  have hd : p.natDegree = 7 := degree_septic _ _ _
  have hn : p ≠ 0 := (monic_septic _ _ _).ne_zero
  have hs : p.Separable := separable (trans_parameter ht) (top_parameter k t)
  have hc : Fintype.card (p.rootSet M) = 7 :=
    (card_rootSet_eq_natDegree hs (IsAlgClosed.splits_codomain _)).trans hd
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hm (x : M) : x ∈ p.rootSet M ↔ f t t (t^6) x = 0 := by
    rw [mem_rootSet_of_ne hn,eval_family]
    rfl
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => (hm _).mp (e i).property,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := e.surjective (⟨x,(hm x).mpr hx⟩ : p.rootSet M)
  exact ⟨i,congrArg Subtype.val hi⟩

include hz in
theorem field_properties (hg : adjoin k⟮t⟯ (Set.range z) = ⊤) :
    CurveField k M ∧ IsGalois k⟮t⟯ M ∧ FiniteDimensional k⟮t⟯ M := by
  letI := charP_of_injective_algebraMap' k k⟮t⟯ 17
  letI := split (s:=parameter k t) hz hg
  letI := IsSplittingField.finiteDimensional M (family (parameter k t))
  have hs := separable (trans_parameter ht) (top_parameter k t)
  exact ⟨generated_curve (trans_parameter ht) (top_parameter k t) (Set.finite_range z) hg,
    IsGalois.of_separable_splitting_field hs,inferInstance⟩

end Septic.HasseWitt
