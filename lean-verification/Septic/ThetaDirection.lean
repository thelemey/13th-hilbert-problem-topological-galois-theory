import Septic.VelocityDescent

/-! Записка 41, §10. Выбор направления непосредственно над E.
Вместо спуска матрицы берётся пересечение поля двойных отношений
с E. Оно имеет ту же достаточную верхнюю оценку размерности. -/
namespace Septic
open Module IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [CharZero E] [CharZero M] [IsGalois E M] [FiniteDimensional E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) {y : Label → M} (hy : PermutesSeven ρ y)
    (hi : Function.Injective y) (ht : Algebra.trdeg k E = 3)

omit [FiniteDimensional E M] in
include hy hi ht in
theorem theta_direction (hz : theta k y = 0) :
    ∃ δ : Derivation k E E, δ ≠ 0 ∧ QuadraticVelocity (prolong M δ) y := by
  let D := crossField k y
  let F := D.comap (IsScalarTower.toAlgHom k E M)
  have r : Realizes k y := fun g => ⟨(ρ g).restrictScalars k,hy g⟩
  have he : Algebra.trdeg k F < Algebra.trdeg k E :=
    (lt_of_le_of_lt (trdeg_intersection_le E D) ((theta_zero_iff r hi).mp hz)).trans_eq ht.symm
  obtain ⟨δ,hn,hδ⟩ := exists_direction F he
  refine ⟨δ,hn,velocity_of_normalized _ hi ?_⟩
  intro i
  have hs : ∀ σ : M ≃ₐ[E] M, ∀ z ∈ D, σ z ∈ D := by
    intro σ
    obtain ⟨g,rfl⟩ := ρ.surjective σ
    exact cross_stable ρ hy hi g
  have ha : IsAlgebraic F (normalized y i) :=
    algebraic_over_intersection D hs (subset_adjoin k _ (Set.mem_range_self i))
  apply kills_algebraic _ _ ha
  intro a
  rw [IsScalarTower.algebraMap_apply F E M,prolong_spec δ _,hδ (algebraMap F E a) a.property,map_zero]

include hy hi ht in
theorem theta_derivative_iff (i : Label) :
    theta k y = 0 ↔
      ∃ δ : Derivation k E E, δ ≠ 0 ∧ ∃ a b c : E, derivativeEval k E (y i) δ =
        algebraMap E M a + algebraMap E M b*y i + algebraMap E M c*y i^2 := by
  constructor
  · intro hz
    obtain ⟨δ,hn,hv⟩ := theta_direction ρ hy hi ht hz
    obtain ⟨a,b,c,h⟩ := velocity_descent ρ hy hi (prolong_spec δ) hv
    exact ⟨δ,hn,a,b,c,h i⟩
  · rintro ⟨δ,hn,a,b,c,h⟩
    have hv := velocity_of_one ρ hy (prolong_spec (P := M) δ) i h
    have r : Realizes k y := fun g => ⟨(ρ g).restrictScalars k,hy g⟩
    rw [theta_zero_iff r hi]
    have hm : Algebra.trdeg k M = 3 := by
      rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]
    have he : crossField k y ≤ constants (prolong M δ) := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨j,rfl⟩
      exact normalized_of_velocity _ hv j
    exact lt_of_le_of_lt (trdeg_le_of_injective (inclusion he) (inclusion he).injective)
      (trdeg_constants _ ((prolong_spec δ).ne_zero hn) hm)

end Septic
