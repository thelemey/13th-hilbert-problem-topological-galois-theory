import Septic.PriceScalarCompare

/-! Записка 58. §4. Степень выбранной компоненты после расширения констант. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 850000 in
theorem positive [CharZero M] (h : F ≤ D) (hp : 0 < extensionDegree F E) :
    0 < extensionDegree D E := by
  let L := adjoin F (E : Set M)
  letI : Algebra F D := (inclusion h).toAlgebra
  letI : IsScalarTower F D M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional F L := finite_of_finrank_pos hp
  obtain ⟨x,hx⟩ := Field.exists_primitive_element F L
  letI : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  have ha := ((Algebra.IsAlgebraic.isAlgebraic (R:=F) x).algHom L.val).tower_top D
  have he : adjoin D (E : Set M) = D⟮x.val⟯ := by
    apply le_antisymm
    · have hl : F⟮x⟯ ≤ (D⟮x.val⟯.restrictScalars F).comap L.val :=
        adjoin_simple_le_iff.mpr (mem_adjoin_simple_self D x.val)
      rw [hx] at hl
      apply adjoin_le_iff.mpr
      intro a hm
      exact hl (show (⟨a,subset_adjoin F _ hm⟩ : L) ∈ (⊤ : IntermediateField F L) from trivial)
    apply adjoin_simple_le_iff.mpr
    have hh : L ≤ (adjoin D (E : Set M)).restrictScalars F :=
      adjoin_le_iff.mpr fun _ hm => subset_adjoin D _ hm
    exact hh x.property
  unfold extensionDegree
  rw [he]
  haveI : FiniteDimensional D D⟮x.val⟯ := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  exact finrank_pos

abbrev scalar (C E : IntermediateField k M) := adjoin C (E : Set M)

theorem scalar_mono (C : IntermediateField k M) (he : F ≤ E) : scalar C F ≤ scalar C E :=
  adjoin_le_iff.mpr fun _ ha => subset_adjoin C _ (he ha)

theorem scalar_degree (C : IntermediateField k M) (he : F ≤ E) :
    extensionDegree (scalar C F) (scalar C E) = extensionDegree (F ⊔ C) E := by
  have ht : (scalar C E).restrictScalars k = C ⊔ E := degree_base _ _
  have hs : (scalar C F).restrictScalars k = F ⊔ C := (degree_base _ _).trans (sup_comm _ _)
  have heq : F ⊔ C ⊔ E = C ⊔ E := by rw [sup_comm F,sup_assoc,sup_eq_right.mpr he]
  rw [← degree_sup (F ⊔ C) E,heq,← ht,← hs,degree_eq (scalar_mono C he)]
  have hh : (scalar C F).restrictScalars k ≤ (scalar C E).restrictScalars k := scalar_mono C he
  rw [degree_eq hh]
  rfl

theorem scalar_dvd [CharZero M] [IsAlgClosed M] (he : F ≤ E)
    (hp : 0 < extensionDegree F E) :
    let C := algebraicClosure k M
    0 < extensionDegree (scalar C F) (scalar C E) ∧
    extensionDegree (scalar C F) (scalar C E) ∣ extensionDegree F E := by
  intro C
  have ht : F ≤ F ⊔ C := le_sup_left
  haveI : (fix F (F ⊔ C)).Normal := normal_constants _
  have hd := index_change ht E
  have hh := positive ht hp
  have hh' : 0 < extensionDegree (F ⊔ C) (F ⊔ C ⊔ E) := by rwa [degree_sup]
  rw [fix_index le_sup_left hh',fix_index he hp,degree_sup] at hd
  rw [scalar_degree C he]
  exact ⟨hh,hd⟩

end Scalar

end Septic.Price
