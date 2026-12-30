import Septic.CurveIndexSurfaceMatrix

/-! Записка 04. §7. Переход от системы уравнений к аффинной параметризации. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {D : IntermediateField k M} {B : Matrix I I M} {x : I → M}
variable {A : I × Option (Option I) → M} {q : M} {V : Matrix I I M}

def rowBlock (A : I × Option (Option I) → M) : Matrix I I M :=
  Matrix.of (fun i j => A (i,some (some j)))

def shiftBlock (A : I × Option (Option I) → M) (q : M) (i : I) := A (i,none)+A (i,some none)*q

noncomputable def backBlock (A : I × Option (Option I) → M) (V : Matrix I I M) :=
  (rowBlock A * V)⁻¹

noncomputable def backShift (A : I × Option (Option I) → M) (V : Matrix I I M) (q : M) :=
  backBlock A V *ᵥ (-shiftBlock A q)

noncomputable def inverseData (A : I × Option (Option I) → M) (V : Matrix I I M) (q : M) :
    I × Option (Option I) → M
  | (i,none) => backShift A V q i
  | (i,some none) => A (i,some none)
  | (i,some (some j)) => backBlock A V i j

theorem row_regular (hi : AlgebraicIndependent k A) : IsUnit (rowBlock A).det := by
  apply matrix_regular (k:=k)
  exact hi.comp (fun p : I × I => (p.1,some (some p.2))) (by
    rintro ⟨i,j⟩ ⟨l,r⟩
    simp)

theorem combined_regular (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) :
    IsUnit (rowBlock A * V).det := by
  rw [det_mul]
  exact (row_regular hi).mul hv

theorem forward_shift (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (q : M) :
    (rowBlock A * V) *ᵥ backShift A V q = -shiftBlock A q :=
  forward_recover (combined_regular hi hv) _

theorem row_recover (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) :
    (backBlock A V)⁻¹ * V⁻¹ = rowBlock A := by
  rw [backBlock,nonsing_inv_nonsing_inv _ (combined_regular hi hv),Matrix.mul_assoc,
    mul_nonsing_inv _ hv,Matrix.mul_one]

end Septic.CurveIndex
