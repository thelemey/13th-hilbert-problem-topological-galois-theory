import Mathlib.LinearAlgebra.Vandermonde
import Septic.NinetyPermutation
import Septic.NinetyWedgeWeights
import Septic.NinetyCycleTypes

/-! Записка 52. Спектр семицикла по определителю Вандермонда. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical
variable {k : Type} [Field k]
open Equiv Equiv.Perm
variable {p q : Perm Label} {t : k} {j : Label → ℕ}

theorem spectral_seven (ho : orderOf p = 7) (ht : IsPrimitiveRoot t 7) :
    SpectrumAt (permRep k p) t sevenList := by
  have hc : (finRotate 7).IsCycle :=
    isCycle_finRotate_of_le (by decide : 2 ≤ 7)
  have he : IsConj (finRotate 7) p := by
    rw [isConj_iff_cycleType_eq,seven_type ho,hc.cycleType,support_finRotate (n:=5)]
    rfl
  refine SpectrumAt.conjugate ?_ he
  let v : Label → k := fun i => t ^ i.val
  have hinj : Function.Injective v := fun i j h => Fin.ext (ht.pow_inj i.isLt j.isLt h)
  refine ⟨vandermonde v,?_,?_⟩
  · unfold Label
    exact (det_vandermonde_ne_zero_iff (v:=v)).mpr hinj
  intro i r
  rw [mul_permRep,vandermonde_apply,vandermonde_apply]
  change v i ^ (finRotate 7 r).val = v i * v i ^ r.val
  have hi : v i ^ 7 = 1 := by
    rw [show v i = t ^ i.val from rfl,← pow_mul,Nat.mul_comm,pow_mul,ht.pow_eq_one,one_pow]
  rw [mul_comm,← pow_succ]
  by_cases hr : r = Fin.last 6
  · subst r
    change v i ^ 0 = v i ^ 7
    rw [hi,pow_zero]
  rw [coe_finRotate_of_ne_last hr]

end Septic.Ninety
