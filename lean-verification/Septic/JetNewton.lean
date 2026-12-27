import Septic.JetRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Записка 40, §5. Существование и единственность струи простой
ветви. На каждом шаге Ньютона ошибка делится на квадрат прежней. -/
namespace Septic
open Polynomial

variable {R : Type} [CommRing R]

theorem quadratic_remainder (p : R[X]) (a h : R) :
    ∃ b, p.eval (a+h) = p.eval a + p.derivative.eval a * h + b * h^2 := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,?_⟩
    rw [eval_add,hu,hv,eval_add,derivative_add,eval_add]
    ring
  | monomial n c ih =>
    obtain ⟨b,hb⟩ := ih
    rw [pow_succ,← mul_assoc]
    generalize C c * X^n = p at hb ⊢
    refine ⟨p.derivative.eval a + b*(a+h),?_⟩
    rw [eval_mul,hb,eval_X,eval_mul,eval_X,derivative_mul,
      derivative_X,eval_add,eval_mul,eval_X,eval_mul,eval_one]
    ring

variable (m : Ideal R) [m.IsMaximal] (r : ℕ)

theorem newton_lift (p : Polynomial (Jet m r)) (u : R ⧸ m)
    (hu : p.eval₂ (residue m r) u = 0)
    (hd : p.derivative.eval₂ (residue m r) u ≠ 0) :
    ∃! a : Jet m r, residue m r a = u ∧ p.eval a = 0 := by
  let f := residue m r
  have he (q : Polynomial (Jet m r)) {a : Jet m r} (ha : f a = u) :
      f (q.eval a) = q.eval₂ f u := by rw [← ha,eval₂_at_apply]
  have lift (n : ℕ) (a : Jet m r) (ha : f a = u) (hn : (p.eval a)^(n+1) = 0) :
      ∃ z, f z = u ∧ p.eval z = 0 := by
    induction n generalizing a with
    | zero => exact ⟨a,ha,by simpa using hn⟩
    | succ n ih =>
      have hd' : IsUnit (p.derivative.eval a) :=
        jet_unit m r ((he p.derivative ha).trans_ne hd)
      obtain ⟨v,hv⟩ := hd'.exists_right_inv
      let h := -(v * p.eval a)
      have hh : f h = 0 := by
        unfold h
        rw [map_neg,map_mul,he p ha,hu,mul_zero,neg_zero]
      refine ih (a+h) (by rw [map_add,ha,hh,add_zero]) ?_
      obtain ⟨b,hb⟩ := quadratic_remainder p a h
      rw [hb,show h = -(v * p.eval a) from rfl,mul_neg,← mul_assoc,hv,one_mul,
        add_neg_cancel,zero_add,neg_sq,mul_pow,mul_pow,mul_pow,← pow_mul (p.eval a),
        pow_eq_zero_of_le (by omega : n+1+1 ≤ 2*(n+1)) hn,mul_zero,mul_zero]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective u
  let a := Ideal.Quotient.mk (m^(r+1)) x
  have ha : f a = u := hx
  obtain ⟨z,hz,h0⟩ := lift r a ha (jet_nilpotent m r ((he p ha).trans hu))
  refine ⟨z,⟨hz,h0⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have hs : f (y-z) = 0 := by rw [map_sub,hz,show f y = u from hy,sub_self]
  obtain ⟨b,hb⟩ := quadratic_remainder p z (y-z)
  rw [add_sub_cancel,hy',h0,zero_add,sq,← mul_assoc,← add_mul] at hb
  have hi : IsUnit (p.derivative.eval z + b * (y-z)) := by
    apply jet_unit m r
    change f _ ≠ 0
    rw [map_add,he _ hz,map_mul,hs,mul_zero,add_zero]
    exact hd
  exact sub_eq_zero.mp (hi.mul_right_eq_zero.mp hb.symm)

end Septic
