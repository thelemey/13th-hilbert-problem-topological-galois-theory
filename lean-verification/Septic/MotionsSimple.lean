import Septic.MotionsFamily

/-! Записка 61. §5. Простота корней f и R по одной частной производной без специализации. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable [CharZero M] {w : M}

omit [CharZero M] in
theorem critical_diff (D : Derivation k M M) (n : ℕ) (f : M[X]) :
    diff D (critical n f) = critical n (diff D f) := by
  ext i
  rw [coeff_diff,critical_coeff,critical_coeff,coeff_diff,Derivation.leibniz,
    map_sub,Derivation.map_natCast,Derivation.map_natCast,sub_zero,smul_zero,
    add_zero,smul_eq_mul]

omit [CharZero M] in
theorem simple_of_motion {p : M[X]} (D : Derivation k M M)
    (hp : p.IsRoot w) (hd : eval w (diff D p) ≠ 0) : p.rootMultiplicity w = 1 := by
  have hn : p ≠ 0 := by intro h;rw [h,map_zero,eval_zero] at hd;contradiction
  apply le_antisymm _ ((rootMultiplicity_pos hn).mpr hp)
  by_contra! h
  have he := diff_eval D w p
  rw [show eval w p = 0 from hp,map_zero,show eval w p.derivative = 0 from
    ((one_lt_rootMultiplicity_iff_isRoot hn).mp h).2,zero_mul,add_zero] at he
  exact hd he.symm

namespace Family
variable (h : Family k n m f)
include h

theorem first_direction : ∃ D : Derivation k M M, diff D f = X := by
  obtain ⟨d,hd⟩ := coordinates_of_independent h.basis.1
  let j : Fin m := ⟨0,h.pos⟩
  refine ⟨d j,?_⟩
  ext i
  rw [coeff_diff,← pow_one (X : M[X]),coeff_X_pow]
  cases i with
  | zero => simp [h.base]
  | succ i =>
    by_cases hi : i < m
    · change d j (parameters f m ⟨i,hi⟩) = _
      rw [hd]
      simp [Fin.ext_iff,j]
    rw [h.top (i+1) (by omega),if_neg (show i+1 ≠ 1 by have := h.pos;omega)]
    split <;> simp

theorem simple_input (hw : f.IsRoot w) : f.rootMultiplicity w = 1 := by
  obtain ⟨d,hd⟩ := h.first_direction
  apply simple_of_motion d hw
  rw [hd,eval_X]
  intro hz
  have he : eval 0 f = 1 := (coeff_zero_eq_eval_zero _).symm.trans h.base
  exact one_ne_zero (he.symm.trans (hz ▸ (show eval w f = 0 from hw)))

theorem simple_critical (hw : (critical n f).IsRoot w) :
    (critical n f).rootMultiplicity w = 1 := by
  obtain ⟨d,hd⟩ := h.first_direction
  apply simple_of_motion d hw
  have hn : (1:M) ≠ n := by
    have hh := h.lt
    have hp := h.pos
    exact_mod_cast (show (1:ℕ) ≠ n by omega)
  have hz : w ≠ 0 := fun he => h.critical_zero (he ▸ (show eval w (critical n f) = 0 from hw))
  rw [critical_diff,hd,critical,derivative_X,mul_one,eval_sub,eval_X,eval_mul,
    eval_C,eval_X,show w - (n:M)*w = (1-(n:M))*w by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hn) hz

end Family

end Septic.Motions
