import Septic.CurveIndexSurfaceAffineMap

/-! Записка 04. §7. Координаты аффинной линейной системы над полем корней. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {z : I → M} {q : k} {V : Matrix I I k}

noncomputable def chartForms (V : Matrix I I k) (q : k) :
    Option (Option I) → MvPolynomial I k
  | none => 1
  | some none => C q
  | some (some i) => ∑ l, C (V i l) * X l

def changeMatrix (M : Type) [Field M] [Algebra k M] (V : Matrix I I k) :=
  V.map (algebraMap k M)

omit [DecidableEq I] in
theorem chart_eval (V : Matrix I I k) (q : k) (z : I → M) :
    (fun p => aeval z (chartForms V q p)) =
      affineCoordinates (changeMatrix M V) (algebraMap k M q) z := by
  funext p
  rcases p with _|(_|i)
  · exact map_one (aeval z)
  · exact aeval_C _ _
  simp [chartForms,affineCoordinates,changeMatrix,mulVec,dotProduct]

omit [DecidableEq I] in
theorem chart_ne (V : Matrix I I k) (q : k) (z : I → M) :
    aeval z (chartForms V q none) ≠ 0 := by simp [chartForms]

theorem change_regular (M : Type) [Field M] [Algebra k M] (h : IsUnit V.det) :
    IsUnit (changeMatrix M V).det := by
  have hh := h.map (algebraMap k M)
  rw [RingHom.map_det] at hh
  exact hh

theorem chart_generated (V : Matrix I I k) (h : IsUnit V.det) (z : I → M) :
    adjoin k (Set.range z) ≤ adjoin k (Set.range (changeMatrix M V *ᵥ z)) := by
  let T := adjoin k (Set.range (changeMatrix M V *ᵥ z))
  have hm (i j) : changeMatrix M V i j ∈ T := T.algebraMap_mem (V i j)
  have he (i) : (changeMatrix M V *ᵥ z) i ∈ T := subset_adjoin _ _ (Set.mem_range_self i)
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have hh := matrix_vector_mem (inverse_mem hm) he i
  rwa [inverse_recover (change_regular M h)] at hh

end Septic.CurveIndex
