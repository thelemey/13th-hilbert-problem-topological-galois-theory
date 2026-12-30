import Septic.MotionsFamily

/-! Записка 61. §3. Цепное правило на движущихся корнях и делимость в (2). -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}

def values (x : Fin n → M) (P : M[X]) (i : Fin n) : M := eval (x i) P

theorem Family.monic (h : Family k n m f) : f.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n h.degree.le (by rw [h.top n h.lt,if_pos rfl])

theorem Family.vanishing (h : Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hp : ∀ i, eval (x i) P = 0) : f ∣ P := by
  apply (modByMonic_eq_zero_iff_dvd h.monic).mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    rw [modByMonic_eq_sub_mul_div P h.monic,eval_sub,eval_mul,hx,zero_mul,sub_zero,hp]
  rw [Fintype.card_fin,← h.degree]
  apply natDegree_modByMonic_lt _ h.monic
  intro he
  have hn := h.degree
  rw [he,natDegree_one] at hn
  exact (h.pos.trans h.lt).ne hn

theorem root_motion (D : Derivation k M M) (hw : eval w f = 0) :
    eval w (diff D f) = -(eval w (derivative f) * D w) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← diff_eval,hw,map_zero]

theorem flow_value (D : Derivation k M M) (n : ℕ) (hw : eval w f = 0) (P : M[X]) :
    eval w (flow D n f P) = w * eval w (derivative f) * D (eval w P) := by
  rw [flow_apply,critical,eval_sub,eval_mul,eval_mul,eval_mul,eval_sub,
    eval_mul,eval_X,eval_mul,hw,root_motion D hw,diff_eval D w P]
  ring

theorem Family.divides (h : Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hd : ∀ i, D (values x P i) = 0) :
    f ∣ flow D n f P := by
  apply h.vanishing hi hx
  intro i
  rw [flow_value D n (hx i),show D (eval (x i) P) = 0 from hd i,mul_zero]

end Septic.Motions
