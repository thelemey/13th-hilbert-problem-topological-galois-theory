import Septic.MotionsTheoremOne

/-! Записка 61. §6. Движение при P=X с одновременной вариацией коэффициентов и направления на базе. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {x : Fin n → M} {f Q : M[X]} {D : Derivation k M M}

abbrev Variations (k M : Type) [Field k] [Field M] [Algebra k M] (d : ℕ) :=
  Derivation k M M × degreeLT M (d+1)

noncomputable def tangent (k : Type) [Field k] [Algebra k M] (x : Fin n → M) (d : ℕ) :
    Variations k M d →ₗ[M] (Fin n → M) where
  toFun v i := v.1 (x i) + eval (x i) v.2.val
  map_add' v w := by
    funext i
    change v.1 _ + w.1 _ + eval _ (v.2.val + w.2.val) = (_ + _) + (_ + _)
    rw [eval_add];ring
  map_smul' c v := by
    funext i
    change c • (v.1 (x i)) + eval (x i) (c • v.2.val) = c • (_ + _)
    rw [eval_smul,smul_add]

noncomputable def tangentPoly (k : Type) [Field k] [Algebra k M] (n d : ℕ) (f : M[X]) :
    Variations k M d →ₗ[M] M[X] where
  toFun v := critical n f * v.2.val - X * diff v.1 f
  map_add' v w := by
    have hh : diff (v.1+w.1) f = diff v.1 f + diff w.1 f := map_add (coefficients k f) _ _
    change critical n f * (v.2.val + w.2.val) - X * diff (v.1+w.1) f = _
    rw [hh];ring
  map_smul' c v := by
    have hh : diff (c • v.1) f = c • diff v.1 f := map_smul (coefficients k f) _ _
    change critical n f * (c • v.2.val) - X * diff (c • v.1) f = c • _
    rw [hh,mul_smul_comm,mul_smul_comm,smul_sub]

theorem Family.tangent_divides (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hv : ∀ i, D (x i) + eval (x i) Q = 0) :
    f ∣ critical n f * Q - X * diff D f := by
  apply h.vanishing hi hx
  intro i
  rw [eval_sub,eval_mul,critical,eval_sub,eval_mul,eval_mul,hx,mul_zero,sub_zero,
    eval_mul,eval_X,root_motion D (hx i),eq_neg_of_add_eq_zero_left (hv i)]
  ring

end Septic.Motions
