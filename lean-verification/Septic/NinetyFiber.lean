import Septic.NinetyCurve
import Septic.NinetySpecial

/-! Записка 52. Специализация семёрки в произвольном конечном слое. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)

include m

omit [CharZero k] [IsAlgClosed k] [CharZero M] in
theorem Model.moving (i : Label) : Transcendental k (z i) :=
  trans_of_value ((root m.eqn i).symm ▸ m.trans :
    Transcendental k (f (algebraMap k M l) (z i)))

omit [CharZero k] [IsAlgClosed k] [CharZero M] in
theorem Model.at_finite (hs : Value w s a) (i : Label) : w.val (z i) ≤ 1 := by
  by_contra! hh
  have ha := Reduces.val_le (show Reduces _ _ _ from hs)
  rw [← root m.eqn i,val_pole w.property hh,map_pow] at ha
  exact (one_lt_pow₀ hh (by decide : (7:ℕ) ≠ 0)).not_ge ha

omit [CharZero k] [IsAlgClosed k] [CharZero M] in
theorem Model.at_infinity (hs : 1 < w.val s) (i : Label) : 1 < w.val (z i) := by
  by_contra! hh
  rw [← root m.eqn i] at hs
  exact hs.not_ge (val_regular w.property hh l)

theorem Model.reduction (hs : Value w s a) :
    ∃ u : Label → k, (∀ i, Value w (z i) (u i)) ∧ sevenPolynomial u = poly l a := by
  choose u hu using fun i => value_exists m.properties.1 (m.at_finite hs i)
  refine ⟨u,hu,Polynomial.funext fun r => ?_⟩
  have hv := vprod univ fun i => vsub (value_const w r) (hu i)
  have he := congrArg (eval (algebraMap k M r)) m.eqn
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,eval_poly] at he ⊢
  rw [he,← map_f] at hv
  exact unique hv (vsub (value_const w _) hs)

omit m [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem in_fiber (he : sevenPolynomial u = poly l a) (i : Label) : f l (u i) = a := by
  have hh := congrArg (eval (u i)) he
  rw [eval_poly,sevenPolynomial,pointsPolynomial,eval_prod] at hh
  exact sub_eq_zero.mp (hh.symm.trans (prod_eq_zero (mem_univ i)
    (by rw [eval_sub,eval_X,eval_C,sub_self])))

omit m [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem hits (he : sevenPolynomial u = poly l a) (ht : f l b = a) : ∃ i, u i = b := by
  have hh := congrArg (eval b) he
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,
    eval_poly,ht,sub_self,prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero] at hh
  exact hh.imp fun _ h => h.symm

end Septic.Ninety
