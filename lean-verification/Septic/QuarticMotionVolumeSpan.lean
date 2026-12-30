import Septic.QuarticMotionFourChart

/-! Записка 62. §6. Порождение линейных образов разностями координатных векторов. -/
namespace Septic.QuarticMotion
open Equiv Finset
open scoped Classical
variable {M : Type} [Field M] {s t : Fin 4 ↪ Label} {y : Label → M}
variable {f : (Label → M) →ₗ[M] (Fin 3 → M)} {u v w : Label → M}

noncomputable def volForm (v w : Fin 3 → M) : (Fin 3 → M) →ₗ[M] M where
  toFun u := vol u v w
  map_add' a b := by simp only [vol,Pi.add_apply];ring
  map_smul' t a := by simp only [vol,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem vol_cycle (a b c : Fin 3 → M) : vol a b c = vol b c a := by
  unfold vol
  ring

theorem axis_sum (x : Label → M) : ∑ i, x i • axis M i = x := by
  funext l
  simp [sum_apply,axis,mul_ite]

variable [CharZero M]

theorem from_differences (hf : f 1 = 0) {g : (Fin 3 → M) →ₗ[M] M}
    (h : ∀ i, g (f (axis M i) - f (axis M 0)) = 0) (x : Label → M) :
    g (f x) = 0 := by
  have he (i : Label) : g (f (axis M i)) = g (f (axis M 0)) := sub_eq_zero.mp
    ((map_sub g _ _).symm.trans (h i))
  have hs : ∑ i, axis M i = 1 := by simpa using axis_sum (1 : Label → M)
  have hc : g (f (axis M 0)) = 0 := by
    have hh := congrArg (fun y => g (f y)) hs
    simp only [map_sum,hf,map_zero,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  rw [← axis_sum x]
  simp only [map_sum,map_smul,he,hc,smul_zero,sum_const_zero]

theorem extend_vol (hf : f 1 = 0) {a b : Fin 3 → M}
    (h : ∀ i, vol (f (axis M i) - f (axis M 0)) a b = 0) (x : Label → M) :
    vol a b (f x) = 0 :=
  (vol_cycle _ _ _).symm.trans (from_differences hf (g:=volForm a b) h x)

end Septic.QuarticMotion
