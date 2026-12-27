import Septic.SharpObstruction
import Septic.RationalRelation
import Septic.OrientedBase

/-! Записка 41, §12. Специализация кольца k[a,b,c] в k[X].
Степень семь требуется над полем определения обеих дробей. -/
namespace Septic.Sharp
open Polynomial Module
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    {a b c x z : Ω}

theorem coeff_dvd (h : AlgebraicIndependent k ![a,b,c]) (hx : f a b c x = 0)
    {F : Type} [Field F] [Algebra (coeffField k a b c) F] [Algebra F Ω]
    [IsScalarTower (coeffField k a b c) F Ω]
    (hd : (minpoly F x).natDegree = 7)
    (h₁ : RationalImage F x z) (h₂ : RationalImage F (exampleValue x) z) :
    3 ∣ finrank (coeffField k a b c) F := by
  let R := Algebra.adjoin k (Set.range ![a,b,c])
  let K := coeffField k a b c
  letI : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv h.aevalEquiv.toRingEquiv
  let φ : R →+* k[X] :=
    ((MvPolynomial.aeval (![0,0,X] : Fin 3 → k[X])).comp h.aevalEquiv.symm.toAlgHom).toRingHom
  let r (i : Fin 3) : R := h.aevalEquiv (MvPolynomial.X i)
  have hφ (i : Fin 3) : φ (r i) = ![(0:k[X]),0,X] i := by
    change (MvPolynomial.aeval (![0,0,X] : Fin 3 → k[X]))
      (h.aevalEquiv.symm (h.aevalEquiv (MvPolynomial.X i))) = _
    rw [AlgEquiv.symm_apply_apply,MvPolynomial.aeval_X]
  let ψ := (algebraMap K F).comp (algebraMap R K)
  have hv (i : Fin 3) : algebraMap F Ω (ψ (r i)) = ![a,b,c] i := by
    rw [show ψ (r i) = algebraMap K F (algebraMap R K (r i)) by rfl,
      ← IsScalarTower.algebraMap_apply K F Ω]
    change algebraMap R Ω (h.aevalEquiv (MvPolynomial.X i)) = _
    rw [h.algebraMap_aevalEquiv,MvPolynomial.aeval_X]
  obtain ⟨W,hn,hw,he⟩ := singular_of_images h₁ h₂
  apply obstruction K φ (a := r 0) (b := r 1) (c := r 2) (hφ 0) (hφ 1) (hφ 2) hn hw
  exact (rows_iff (a := ψ (r 0)) (b := ψ (r 1)) (c := ψ (r 2)) hd
    (by rw [hv,hv,hv]; exact hx) W).mp he

end Septic.Sharp
