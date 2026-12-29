import Septic.CoverDegree

/-! Записка 49, §7. Степень параметра при расширении поля констант не растёт. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {k F M K : Type} [Field k] [Field F] [Field M] [Field K]
    [Algebra k M] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    {j : M →ₐ[k] K} {x : M} {v : Valuation M ℤᵐ⁰} {w : Valuation K ℤᵐ⁰}
    {d : Derivation k M M} {D : Derivation F K K}

open Module

theorem composite_degree_le [CharZero k] [FiniteDimensional k M]
    (gen : adjoin F (Set.range j) = ⊤) : finrank F K ≤ finrank k M := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element k M
  have he : F⟮j y⟯ = ⊤ := by
    have hl : k⟮y⟯ ≤ (F⟮j y⟯.restrictScalars k).comap j :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self F (j y))
    rw [hy] at hl
    apply top_le_iff.mp
    rw [← gen,adjoin_le_iff]
    rintro _ ⟨u,rfl⟩
    exact hl (show u ∈ (⊤ : IntermediateField k M) from trivial)
  have hy' := Algebra.IsAlgebraic.isAlgebraic (R := k) y
  have hj := hy'.algHom j
  rw [← IntermediateField.finrank_top' (F := F) (E := K),← he,
    adjoin.finrank (hj.tower_top F).isIntegral]
  have hb := Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower k F (j y))
    (Polynomial.map_ne_zero (minpoly.ne_zero hj.isIntegral))
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k F).injective,
    minpoly.algHom_eq j j.injective,← adjoin.finrank hy'.isIntegral,hy,
    IntermediateField.finrank_top'] at hb
  exact hb

theorem parameter_change_le [CharZero k] [FiniteDimensional k⟮x⟯ M]
    (gen : adjoin F (Set.range j) = ⊤) :
    finrank F⟮j x⟯ K ≤ finrank k⟮x⟯ M := by
  let A := k⟮x⟯
  let B := F⟮j x⟯
  have hl : A ≤ (B.restrictScalars k).comap j :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self F (j x))
  let f := (j.comp A.val).codRestrict (B.restrictScalars k).toSubalgebra (fun y => hl y.property)
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Algebra A K := (j.comp A.val).toRingHom.toAlgebra
  letI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : M →ₐ[A] K := { j.toRingHom with commutes' := fun _ => rfl }
  apply composite_degree_le (j := g)
  apply top_le_iff.mp
  intro u _
  have hh : adjoin F (Set.range j) ≤ (adjoin B (Set.range g)).restrictScalars F :=
    adjoin_le_iff.mpr (fun _ hx => subset_adjoin B _ hx)
  rw [gen] at hh
  exact hh (show u ∈ (⊤ : IntermediateField F K) from trivial)

end Septic
