import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! Записка 04. §7. Обратная матрица над полем коэффициентов. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {D : IntermediateField k M} {B : Matrix I I M} {x : I → M}

theorem matrix_regular (h : AlgebraicIndependent k (fun p : I × I => B p.1 p.2)) :
    IsUnit B.det := by
  apply isUnit_iff_ne_zero.mpr
  have hn : (aeval (fun p : I × I => B p.1 p.2)) (mvPolynomialX I I k).det ≠ 0 := by
    intro he
    exact det_mvPolynomialX_ne_zero (m:=I) (R:=k) (h (he.trans (map_zero _).symm))
  rw [AlgHom.map_det,mvPolynomialX_mapMatrix_aeval] at hn
  exact hn

theorem inverse_mem (h : ∀ i j, B i j ∈ D) (i j : I) : B⁻¹ i j ∈ D := by
  let C := Matrix.of fun i j => (⟨B i j,h i j⟩ : D)
  have he : D.val.mapMatrix C = B := rfl
  have hd : D.val C.det = B.det := by rw [AlgHom.map_det,he]
  have ha : D.val.mapMatrix C.adjugate = B.adjugate := by rw [AlgHom.map_adjugate,he]
  have hv : D.val (C⁻¹ i j) = B⁻¹ i j := by
    rw [Matrix.inv_def,Matrix.inv_def,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      Ring.inverse_eq_inv,Ring.inverse_eq_inv,map_mul,map_inv₀,hd]
    exact congrArg (fun t => B.det⁻¹ * t) (congrArg (fun A => A i j) ha)
  exact hv ▸ (C⁻¹ i j).property

omit [DecidableEq I] in
theorem matrix_vector_mem (h : ∀ i j, B i j ∈ D) (hx : ∀ i, x i ∈ D) (i : I) :
    (B *ᵥ x) i ∈ D :=
  D.sum_mem (fun j _ => D.mul_mem (h i j) (hx j))

theorem inverse_recover (h : IsUnit B.det) (x : I → M) : B⁻¹ *ᵥ (B *ᵥ x) = x := by
  rw [mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec]

theorem forward_recover (h : IsUnit B.det) (x : I → M) : B *ᵥ (B⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec,mul_nonsing_inv _ h,one_mulVec]

end Septic.CurveIndex
