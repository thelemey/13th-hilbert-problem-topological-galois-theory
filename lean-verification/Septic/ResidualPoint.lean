import Septic.ResidualFactor
import Septic.ResultantMatch

/-! Записка 47. Существование и единственность остаточной пары
вне семи заданных вертикалей. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
open Polynomial

def residualNormal (U W : Form M) :=
  normal (specialize U (residualX U W)) (specialize W (residualX U W))

def residualY (U W : Form M) := residualNormal U W 1 / residualNormal U W 0

theorem quad_solve (v w : Row M) (h : normal v w 0 ≠ 0)
    (he : normal v w 1^2 - normal v w 0 * normal v w 2 = 0) :
    let t := normal v w 1 / normal v w 0
    quad v t = 0 ∧ quad w t = 0 := by
  let n := normal v w
  have hh (u : Row M) (hu : u 0*n 0 + u 1*n 1 + u 2*n 2 = 0) :
      quad u (n 1/n 0) = 0 := by
    have hz : n 0 ≠ 0 := h
    unfold quad
    field_simp
    change n 1^2 - n 0 * n 2 = 0 at he
    linear_combination n 0 * hu + u 2 * he
  exact ⟨hh v (by simp [n,normal];ring),hh w (by simp [n,normal];ring)⟩

theorem residual_pair (hx : RootLabels a b c x) (h : Fits x T 1 0 U) (g : Fits x T 0 1 W)
    (hn : baseResultant U W ≠ 0) (hm : residualNormal U W 0 ≠ 0) :
    atPair U (residualX U W) (residualY U W) = 0 ∧
    atPair W (residualX U W) (residualY U W) = 0 := by
  apply quad_solve _ _ hm
  have he := eliminant_eval U W (residualX U W)
  dsimp only at he
  rw [← he,eliminant_factor hx h g,eval_mul,eval_add,eval_mul,eval_C,eval_X,eval_C,
    residualX,mul_div_cancel₀ _ hn,sub_add_cancel,zero_mul]

theorem residual_only (hx : RootLabels a b c x) (h : Fits x T 1 0 U) (g : Fits x T 0 1 W)
    (hn : baseResultant U W ≠ 0) (hm : residualNormal U W 0 ≠ 0)
    {r s : M} (hr : ∀ i, r ≠ x i) (hu : atPair U r s = 0) (hw : atPair W r s = 0) :
    r = residualX U W ∧ s = residualY U W := by
  have he := eliminant_zero hu hw
  rw [eliminant_factor hx h g,eval_mul,eval_add,eval_mul,eval_C,eval_X,eval_C] at he
  have hh : (septic a b c).eval r ≠ 0 := by
    intro ht
    obtain ⟨i,hi⟩ := hx.all r (by simpa [septic,f] using ht)
    exact hr i hi.symm
  have hl : r = residualX U W := by
    rw [residualX,eq_div_iff hn,mul_comm,eq_sub_iff_add_eq]
    exact (mul_eq_zero.mp he).resolve_right hh
  subst r
  have hp := residual_pair hx h g hn hm
  exact ⟨rfl,common_quad_unique _ _ (isUnit_iff_ne_zero.mpr hm) hu hw hp.1 hp.2⟩

end Septic.Diagram
