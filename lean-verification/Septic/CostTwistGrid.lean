import Septic.CostTwistCoordinates

/-! Записка 60. §4. Интерполяционная матрица над константами, задающая стандартную редукцию скрученного сечения. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}

variable (k : Type) [Field k]

noncomputable def gridBasis (h : m+1 ≤ n) (u : Fin n × Fin (m+1)) : k :=
  (Matrix.vandermonde (fun i : Fin n => (i.val:k)))⁻¹ u.1 (Fin.castLE h u.2)

theorem grid_pivot (e : Fin m ⊕ Fin r ≃ Fin n) (i) :
    grid k e i = ((pivot e i).val:k) := by
  obtain ⟨i|i,rfl⟩ := e.surjective i <;> simp [grid,pivot]

theorem grid_basis [CharZero k] (h : m+1 ≤ n) (e : Fin m ⊕ Fin r ≃ Fin n)
    (u : Fin n × Fin (m+1)) :
    twisted (grid k e) (gridBasis k h) u = specialPlane k e u := by
  let V := Matrix.vandermonde (fun i : Fin n => (i.val:k))
  have hi : Function.Injective (fun i : Fin n => (i.val:k)) :=
    fun i j he => Fin.ext (Nat.cast_injective he)
  have he : V * V⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi))
  have hv := congrArg (fun W : Matrix (Fin n) (Fin n) k =>
    W (Fin.castLE h (pivot e u.1)) (Fin.castLE h u.2)) he
  simpa only [V,Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply,
    Fin.castLE_inj,twisted,grid_pivot,gridBasis,specialPlane] using hv

end Septic.Cost
