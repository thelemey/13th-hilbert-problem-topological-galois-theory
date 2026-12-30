import Septic.CurveIndexSurfaceAffine

/-! Записка 04. §7. Прямое и обратное отображения общей аффинной замены. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {D : IntermediateField k M} {B : Matrix I I M} {x : I → M}
variable {A : I × Option (Option I) → M} {q : M} {V : Matrix I I M}

def affineValue (A : I × Option (Option I) → M) (V : Matrix I I M) (q : M)
    (x : I → M) : I → M := shiftBlock A q + (rowBlock A * V) *ᵥ x

noncomputable def inverseValue (A : I × Option (Option I) → M) (V : Matrix I I M) (q : M)
    (x : I → M) : I → M :=
  backShift A V q + backBlock A V *ᵥ x

theorem affine_inverse (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (q : M) (x : I → M) :
    affineValue A V q (inverseValue A V q x) = x := by
  rw [affineValue,inverseValue,mulVec_add,forward_shift hi hv,backBlock,
    forward_recover (combined_regular hi hv),add_neg_cancel_left]

theorem inverse_affine (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (q : M) (x : I → M) :
    inverseValue A V q (affineValue A V q x) = x := by
  rw [affineValue,inverseValue,backShift,backBlock,mulVec_add,mulVec_neg,
    inverse_recover (combined_regular hi hv),neg_add_cancel_left]

def affineCoordinates (V : Matrix I I M) (q : M) (x : I → M) : Option (Option I) → M
  | none => 1
  | some none => q
  | some (some j) => (V *ᵥ x) j

omit [DecidableEq I] in
theorem affine_expand (A : I × Option (Option I) → M) (V : Matrix I I M) (q : M)
    (x : I → M) (i : I) :
    ∑ j, A (i,j) * affineCoordinates V q x j = affineValue A V q x i := by
  rw [Fintype.sum_option,Fintype.sum_option,affineValue,Pi.add_apply,shiftBlock,
    ← mulVec_mulVec,affineCoordinates,mul_one,← add_assoc]
  rfl

end Septic.CurveIndex
