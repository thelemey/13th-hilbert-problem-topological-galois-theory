import Septic.MotionsParameterSpecialization

/-! Записка 61. §6. Независимость после одной специализации влечёт независимость над полем общих параметров. -/
namespace Septic.Motions
open MvPolynomial Finset IntermediateField
open scoped Classical
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] {t : I → M}

theorem independent_parameters (Y : J → MvPolynomial I E)
    (hy : AlgebraicIndependent F (fun j => aeval (0 : I → E) (Y j)))
    (ht : AlgebraicIndependent E t) (s : Finset I) :
    AlgebraicIndependent F (parameterValues s Y t) := by
  induction s using Finset.induction_on with
  | empty =>
    have he := hy.sumElim_comp ht
    have hh : parameterValues ∅ Y t = Sum.elim t
        (algebraMap E M ∘ (fun j => aeval (0 : I → E) (Y j))) ∘ Equiv.sumComm J I := by
      funext l
      cases l with
      | inr i => rfl
      | inl j =>
        change aeval (fun q => if q ∈ (∅ : Finset I) then t q else 0) (Y j) =
          algebraMap E M (aeval (0 : I → E) (Y j))
        rw [← aeval_algebraMap_apply]
        simp [Function.comp_def]
    rw [hh]
    exact he.comp _ (Equiv.sumComm _ _).injective
  | @insert i s hi ih =>
    apply independent_by_drop _ (Sum.inr i)
    · exact fun hz => ht.transcendental i (by
        change t i = 0 at hz
        rw [hz];exact isAlgebraic_zero)
    intro P hp
    exact ih.eq_zero_of_aeval_eq_zero _ (delete_parameter s hi Y P ht hp)

theorem independent_specialization [Fintype I] (Y : J → MvPolynomial I E)
    (hy : AlgebraicIndependent F (fun j => aeval (0 : I → E) (Y j)))
    (ht : AlgebraicIndependent E t) :
    AlgebraicIndependent (adjoin F (Set.range t)) (fun j => aeval t (Y j)) := by
  have he := independent_parameters Y hy ht univ
  simp only [parameterValues,mem_univ,if_true] at he
  exact algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp he).2

end Septic.Motions
