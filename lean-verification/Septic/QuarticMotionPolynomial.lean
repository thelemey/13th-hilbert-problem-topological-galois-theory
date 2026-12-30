import Septic.QuarticMotionFour

/-! Записка 62. §3. Масштабирование входов и четырёх коэффициентов подстановки. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

noncomputable def poly (p : Fin 4 → M) : M[X] :=
  C (p 0) * X^4 + C (p 1) * X^3 + C (p 2) * X^2 + C (p 3) * X

noncomputable def quartic (u v w : M) := poly ![1,u,v,w]

theorem poly_bound (p : Fin 4 → M) : (poly p).natDegree ≤ 4 := by
  unfold poly
  compute_degree!

theorem poly_coef (p : Fin 4 → M) (i : Fin 4) : (poly p).coeff (4-i.val) = p i := by
  fin_cases i <;> norm_num [poly,coeff_C_mul,coeff_X_pow,coeff_X] <;> rfl

theorem poly_pos {p : Fin 4 → M} (h : ∃ i, p i ≠ 0) : 0 < (poly p).natDegree := by
  obtain ⟨i,hi⟩ := h
  have hh : (poly p).coeff (4-i.val) ≠ 0 := by rw [poly_coef];exact hi
  exact lt_of_lt_of_le (by omega) (le_natDegree_of_ne_zero hh)

theorem top_ne {p : Fin 4 → M} (h : 4 ≤ (poly p).natDegree) : p 0 ≠ 0 := by
  have he : (poly p).natDegree = 4 := le_antisymm (poly_bound p) h
  have hn := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by rw [he];exact Nat.succ_pos 3))
  rw [leadingCoeff,he] at hn
  exact (poly_coef p 0).symm.trans_ne hn

theorem quartic_top (u v w : M) : (quartic u v w).coeff 4 = 1 :=
  poly_coef ![1,u,v,w] 0

theorem quartic_degree (u v w : M) : (quartic u v w).natDegree = 4 :=
  le_antisymm (poly_bound _) (le_natDegree_of_ne_zero ((quartic_top u v w).trans_ne one_ne_zero))

theorem quartic_zero (u v w : M) : eval 0 (quartic u v w) = 0 := by simp [quartic,poly]

def rescale (c u v w : M) : Fin 4 → M := ![1,c*u,c^2*v,c^3*w]

theorem poly_scale (d c u v w t : M) :
    eval (c*t) (poly (fun i => d * rescale c u v w i)) = d*c^4 * eval t (quartic u v w) := by
  simp [poly,rescale,quartic]
  ring

theorem limit_formula (x : Label → M) (u v w a : M) (he : ∀ i, eval (x i) (quartic u v w) = a)
    (hc : (univ.image x).card = 4) :
    quartic u v w = factor x - C (∏ t ∈ univ.image x, t) := by
  have hh := polynomial_unique he hc (quartic_degree u v w).le (quartic_top u v w)
  have hz := congrArg (eval 0) hh
  rw [eval_sub,quartic_zero,eval_C,zero_sub,factor,eval_prod] at hz
  simp only [eval_sub,eval_X,eval_C,zero_sub] at hz
  rw [Finset.prod_neg (s:=univ.image x) (f:=fun a => a),hc] at hz
  norm_num at hz
  rw [← hz,map_neg,← hh]
  ring

end Septic.QuarticMotion
