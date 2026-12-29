import Septic.NinetyCurve
import Septic.NinetySpecial
import Septic.TameIndex

/-! Записка 52. Порядок функции после подстановки равен кратности корня, умноженной на порядок локальной координаты. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}

theorem poly_value (hx : Value w x a) (P : k[X]) : Value w (aeval x P) (P.eval a) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add]; exact vadd hp hq
  | monomial n t =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,eval_mul,eval_C,eval_pow,eval_X]
    exact vmul (value_const w t) (vpow hx n)

theorem eval_order (hx : Value w x a) (hn : x - algebraMap k M a ≠ 0)
    (P : k[X]) (hp : P ≠ 0) :
    placeOrder w.val (aeval x P) =
      (P.rootMultiplicity a : ℤ)*placeOrder w.val (x-algebraMap k M a) := by
  obtain ⟨Q,hQ,hq⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have he : constResidue w (Q.eval a) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (fun hu => hq (dvd_iff_isRoot.mpr hu))
  have hv := poly_value hx Q
  unfold Value at hv
  conv_lhs => rw [hQ,map_mul,map_pow,map_sub,aeval_X,aeval_C]
  rw [order_mul _ (pow_ne_zero _ hn) (hv.ne_zero he),hv.order_zero he,add_zero,order_power]

theorem local_order (hx : Value w x b) (ht : Transcendental k x)
    (he : f (algebraMap k M l) x = s) (a : k) :
    placeOrder w.val (algebraMap k M a - s) =
      ((poly l a).rootMultiplicity b : ℤ) * placeOrder w.val (x-algebraMap k M b) := by
  have hn : x - algebraMap k M b ≠ 0 := sub_ne_zero.mpr fun hh =>
    ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) b)
  have hh := eval_order hx hn (poly l a) (poly_monic _ _).ne_zero
  have hu : aeval x (poly l a) = s - algebraMap k M a := by
    simp only [poly,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C]
    exact congrArg (· - algebraMap k M a) he
  rw [hu] at hh
  rw [← hh,placeOrder,placeOrder,← neg_sub,w.val.map_neg]

end Septic.Ninety
