import Septic.HasseIrreducible
import Septic.NinetyLocal

/-! Записка 55. §2. Специализация маркированных корней в любом конечном слое и существование места над ним. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Ninety

theorem finite_value (hv : Value w t a) : w.val t ≤ 1 := by
  simpa only [sub_add_cancel] using
    w.val.map_add_le (value_iff.mp hv).le (w.property.2 a)

include hz in
theorem reduction [IsAlgClosed k] (h : CurveField k M) (hv : Value w t a) :
    ∃ u : Label → k, (∀ i, Value w (z i) (u i)) ∧ sevenPolynomial u = family a := by
  choose u hu using fun i => value_exists h (finite_root (hz.roots i) (finite_value hv))
  refine ⟨u,hu,?_⟩
  apply Polynomial.funext
  intro r
  have hc := value_const w r
  have hp := vprod univ fun i => vsub hc (hu i)
  have he := congrArg (eval (algebraMap k M r)) (septic_product hz)
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,family,
    septic,eval_add,eval_mul,eval_pow,eval_one] at he ⊢
  rw [he] at hp
  exact Ninety.unique hp (vadd (vadd (vadd (vadd (vpow hc 7) (vmul hv (vpow hc 3)))
    (vmul hv (vpow hc 2))) (vmul (vpow hv 6) hc)) (vone w))

include h ht in
theorem place_exists [IsAlgClosed k] [CharP M 17] (a : k) :
    ∃ w : Place k M, Value w t a := by
  obtain ⟨v,hv,hp⟩ := Frobenius.pole_exists h
    (inverse_transcendental (shift_transcendental ht a))
  refine ⟨⟨v,hv⟩,value_iff.mpr ?_⟩
  have hh := value_iff.mp (vinv (w:=⟨v,hv⟩) hp)
  rw [inv_inv,map_zero,sub_zero] at hh
  rw [← neg_sub,Valuation.map_neg]
  exact hh

end Septic.HasseWitt
