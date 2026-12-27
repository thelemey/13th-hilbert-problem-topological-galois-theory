import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.LinearCombination

/-! Записка 41, §12. Критерий отсутствия полиномиального корня
кубики по приближению на бесконечности. Доказательство работает
над любым полем с указанными степенями. -/
namespace Septic
open Polynomial

variable {k : Type} [Field k] {B C D r s : k[X]}

def monicValue {R : Type} [CommRing R] (b c d t : R) := t^3 + b*t^2 + c*t + d

private theorem poly_ne {p : k[X]} (hp : 0 < p.natDegree) : p ≠ 0 := by
  intro h
  simp [h] at hp

theorem cubic_root_degree (hb : B.natDegree = 3) (hc : C.natDegree ≤ 5)
    (hd : D.natDegree = 8) (hr : monicValue B C D r = 0) :
    r.natDegree = 3 ∧ (r+B).natDegree ≤ 2 := by
  have he : r^2*(r+B) = -(C*r+D) := by
    unfold monicValue at hr
    linear_combination hr
  have hl := natDegree_mul_le (p := C) (q := r)
  have hu := natDegree_add_le (C*r) D
  have hh : r.natDegree ≤ 3 := by
    by_contra! h
    have hg := natDegree_add_eq_left_of_natDegree_lt (p := r) (q := B) (by omega)
    have hm := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero 2 (poly_ne (p := r) (by omega))) (poly_ne (p := r+B) (by omega)),
      natDegree_pow,hg,natDegree_neg] at hm
    omega
  have ht : 3 ≤ r.natDegree := by
    by_contra! h
    have hg := natDegree_add_le r B
    have hm := natDegree_mul_le (p := r^2) (q := r+B)
    rw [he,natDegree_neg,natDegree_add_eq_right_of_natDegree_lt (show (C*r).natDegree < D.natDegree by omega),
      natDegree_pow] at hm
    omega
  refine ⟨le_antisymm hh ht,?_⟩
  by_contra! h
  have hm := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero 2 (poly_ne (p := r) (by omega))) (poly_ne (p := r+B) (by omega)),
    natDegree_pow,natDegree_neg] at hm
  omega

theorem no_polynomial_root (hb : B.natDegree = 3) (hc : C.natDegree ≤ 5)
    (hd : D.natDegree = 8) (hs : s.natDegree = 3) (ht : (s+B).natDegree ≤ 2)
    (he : (monicValue B C D s).natDegree ≤ 5) (hn : monicValue B C D s ≠ 0) :
    monicValue B C D r ≠ 0 := by
  intro hr
  obtain ⟨hr',ht'⟩ := cubic_root_degree hb hc hd hr
  let T := (s+B)*s + (r+B)*r + C
  have hl : T.natDegree ≤ 5 := by
    apply natDegree_add_le_of_degree_le _ hc
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  have hm : (s*r).natDegree = 6 := by
    rw [natDegree_mul (poly_ne (p := s) (by omega)) (poly_ne (p := r) (by omega)),hs,hr']
  have hh : (s*r+T).natDegree = 6 :=
    (natDegree_add_eq_left_of_natDegree_lt (show T.natDegree < (s*r).natDegree by omega)).trans hm
  have hw : monicValue B C D s = (s-r)*(s*r+T) := by
    unfold T monicValue
    unfold monicValue at hr
    linear_combination hr
  rw [hw] at hn he
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hh] at he
  omega

end Septic
