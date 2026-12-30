import Septic.PriceCutFinite
import Mathlib.RingTheory.Localization.FractionRing

/-! Записка 58. §8. Реализация поля кривой внутри поля свободных параметров. -/
namespace Septic.Price
open IntermediateField
open scoped Classical

open MvPolynomial

theorem cut_model (k U : Type) [Field k] [Field U] [Algebra k U] [CharZero U] (n : ℕ) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : CharZero M)
      (D : IntermediateField k M) (_ : U ≃ₐ[k] D) (t : Fin n → M),
        AlgebraicIndependent D t ∧ adjoin D (Set.range t) = ⊤ := by
  let A := MvPolynomial (Fin n) U
  let M := FractionRing A
  letI : Algebra k M := ((algebraMap U M).comp (algebraMap k U)).toAlgebra
  letI : IsScalarTower k U M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := IsScalarTower.toAlgHom k U M
  let D := j.fieldRange
  let e : U ≃ₐ[k] D := AlgEquiv.ofInjectiveField j
  let t (i : Fin n) := algebraMap A M (X i)
  have ht : AlgebraicIndependent U t := (MvPolynomial.algebraicIndependent_X (Fin n) U).map'
    (f:=IsScalarTower.toAlgHom U A M) (IsFractionRing.injective _ _)
  refine ⟨M,inferInstance,inferInstance,inferInstance,D,e,t,?_,?_⟩
  · letI : Algebra D U := e.symm.toAlgHom.toAlgebra
    letI : IsScalarTower D U M := IsScalarTower.of_algebraMap_eq fun b =>
      congrArg Subtype.val (e.apply_symm_apply b).symm
    exact ht.restrictScalars (algebraMap D U).injective
  let L := adjoin D (Set.range t)
  have hh (p : MvPolynomial (Fin n) U) : algebraMap A M p ∈ L := by
    induction p using MvPolynomial.induction_on with
    | C a => exact L.algebraMap_mem (e a)
    | add p q hp hq => rw [map_add];exact L.add_mem hp hq
    | mul_X p i hp => rw [map_mul];exact L.mul_mem hp (subset_adjoin _ _ (Set.mem_range_self i))
  refine top_le_iff.mp ?_
  intro z _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (A:=A) z
  exact L.div_mem (hh p) (hh q)

end Septic.Price
