import Septic.PencilSection

/-! Записка 49, §6. Восемь простых абсцисс и единственность листа.
Проверка включает точки ветвления, где второй лист совпадает с первым. -/
namespace Septic.Diagram.PencilNorm
open Polynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {a b c : M}
    {x t : Label → M} {A U W : Form M} {z : Row M} {r v : M}

theorem norm_roots [CharZero M] (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (i : Fin 3) (r : M) :
    (normPoly (member U W (z i)) W).eval r = 0 ↔
      r = residualX U W ∨ ∃ m, x m = r := by
  obtain ⟨hn,he⟩ := norm_factor h hx i
  have hf : (septic a b c).eval r = 0 ↔ ∃ m, x m = r := by
    have hr : (septic a b c).eval r = f a b c r := by simp [septic,f]
    rw [hr]
    exact ⟨hx.all r,by rintro ⟨m,rfl⟩; exact hx.roots m⟩
  rw [he,eval_mul,eval_mul,eval_C,eval_sub,eval_X,eval_C,mul_eq_zero,mul_eq_zero,
    sub_eq_zero,hf]
  simp [hn]

theorem norm_simple [CharZero M] [IsAlgClosed M] (hi : AlgebraicIndependent k ![a,b,c])
    (h : RegularPencil x t U W z) (hx : RootLabels a b c x) (i : Fin 3)
    (hr : (normPoly (member U W (z i)) W).eval r = 0) :
    (derivative (normPoly (member U W (z i)) W)).eval r ≠ 0 := by
  obtain ⟨hn,he⟩ := norm_factor h hx i
  rw [he]
  simp only [derivative_mul,derivative_C,map_sub,derivative_X,zero_mul,sub_zero,mul_one,
    zero_add,eval_add,eval_mul,eval_C,eval_sub,eval_X]
  rcases (norm_roots h hx i r).mp hr with heq | ⟨m,heq⟩
  · have hs : (septic a b c).eval r ≠ 0 := by
      intro hz
      have hh : f a b c r = 0 := by simpa [septic,f] using hz
      obtain ⟨j,hj⟩ := hx.all r hh
      exact h.eighth j (heq.symm.trans hj.symm)
    rw [← heq,sub_self,mul_zero,zero_mul,add_zero]
    exact mul_ne_zero hn hs
  · subst r
    have hm : (septic a b c).eval (x m) = 0 := by simpa [septic,f] using hx.roots m
    have hd := (separable_septic hi).aeval_derivative_ne_zero
      (x := x m) (by rw [eval_septic,hx.roots])
    rw [hm,mul_zero,zero_add]
    refine mul_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr (h.eighth m).symm)) ?_
    simpa only [aeval_def,Algebra.algebraMap_self,eval₂_id] using hd

theorem odd_ne (hr : (normPoly A W).eval r = 0)
    (hs : (derivative (normPoly A W)).eval r ≠ 0) : (oddPoly A W).eval r ≠ 0 := by
  intro he
  have hf : (evenPoly A W).eval r = 0 := by
    simpa [normPoly,he] using hr
  apply hs
  simp [normPoly,derivative_mul,derivative_pow,hf,he]

def OnSection (A W : Form M) (r v : M) :=
  v^2 = quarticAt (branchQuartic A) r ∧ (evenPoly A W).eval r + v*(oddPoly A W).eval r = 0

theorem on_norm (hp : OnSection A W r v) : (normPoly A W).eval r = 0 := by
  rw [normPoly,eval_sub,eval_pow,eval_mul,eval_pow,cover_eval,← hp.1,
    eq_neg_of_add_eq_zero_left hp.2,neg_sq,mul_pow,sub_self]

theorem unique_sheet (hp : OnSection A W r v) (hs : (derivative (normPoly A W)).eval r ≠ 0)
    {w : M} (h : (evenPoly A W).eval r + w*(oddPoly A W).eval r = 0) : v = w := by
  apply mul_right_cancel₀ (odd_ne (on_norm hp) hs)
  linear_combination hp.2 - h

end Septic.Diagram.PencilNorm
