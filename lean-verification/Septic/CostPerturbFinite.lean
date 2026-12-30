import Septic.CostPerturb

/-! Записка 60. §4. Специализация произвольной конечной системы независимых параметров с заданным полем вычетов. -/
namespace Septic.Cost
open IntermediateField
open scoped Classical
variable {M I : Type} [Field M] [IsAlgClosed M] [CharZero M] [Fintype I]

theorem perturb_finite (c : I → M) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra M Ω) (_ : IsAlgClosed Ω)
      (y : I → Ω) (V : ValuationSubring Ω) (j : M ≃+* Resid V),
      AlgebraicIndependent M y ∧ ∀ i, Reduces V (y i) (j (c i)) := by
  let R := MvPolynomial (Fin (Fintype.card I)) M
  let F := FractionRing R
  let K := AlgebraicClosure F
  let e := Fintype.equivFin I
  have ha := (MvPolynomial.algebraicIndependent_X (Fin (Fintype.card I)) M).map'
    (f:=IsScalarTower.toAlgHom M R F) (IsFractionRing.injective R F)
  let x (i : Fin (Fintype.card I)) : K := algebraMap F K (algebraMap R F (MvPolynomial.X i))
  have hi : AlgebraicIndependent M x := ha.map' (f:=IsScalarTower.toAlgHom M F K)
    (algebraMap F K).injective
  obtain ⟨L,z,hL,hz,hg,_⟩ := matrix_closure hi
  obtain ⟨y,V,j,hy,hr⟩ := perturb hz (c ∘ e.symm)
  exact ⟨L,inferInstance,inferInstance,hL,y ∘ e,V,j,hy.comp e e.injective,fun i => by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hr (e i)⟩

end Septic.Cost
