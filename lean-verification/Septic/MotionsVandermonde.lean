import Septic.MotionsPartials
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 61. §5. Точная формула для якобиана критических значений в порядке убывания степеней. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

theorem Family.critical_jacobian [CharZero M] (h : Family k n m f)
    {w : Fin m → M} (hi : Function.Injective w) (hw : ∀ i, (critical n f).IsRoot (w i)) :
    ∃ d : Fin m → Derivation k M M,
      (∀ i j, d j (parameters f m i.rev) = if i = j then 1 else 0) ∧
      (∀ i j, d j (target n f (w i)) = (w i)⁻¹ ^ (n-m+j.val)) ∧
      let J := Matrix.of fun i j => d j (target n f (w i))
      J.det = (∏ i, (w i)⁻¹ ^ (n-m)) *
        ∏ i, ∏ j ∈ Finset.Ioi i, ((w j)⁻¹ - (w i)⁻¹) ∧ J.det ≠ 0 := by
  obtain ⟨d,hd,hm⟩ := h.speed_matrix hw
  refine ⟨d,hd,hm,?_⟩
  intro J
  let v := fun i => (w i)⁻¹
  have he : J = Matrix.of (fun i j => (w i)⁻¹ ^ (n-m) * Matrix.vandermonde v i j) := by
    ext i j
    rw [show J i j = _ from hm i j,Matrix.of_apply,Matrix.vandermonde_apply,pow_add]
  rw [he,Matrix.det_mul_column]
  refine ⟨by rw [Matrix.det_vandermonde],mul_ne_zero ?_ ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (inv_ne_zero (h.critical_ne (hw i)))
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (inv_injective.comp hi)

end Septic.Motions
