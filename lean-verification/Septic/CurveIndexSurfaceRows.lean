import Septic.CurveIndexSurfaceForms
import Septic.CurveIndexSurfaceAffineCount
import Septic.CurveIndexSurfaceLength

/-! Записка 04. §7. Три строки в координатах инцидентности и число их решений. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : k}
    {A : Fin 7 × Option (Option (Fin 7)) → M} {V : Matrix (Fin 7) (Fin 7) k}
    {x : Fin 7 → M}

def threeRows (A : Fin 7 × Option (Option (Fin 7)) → M)
    (p : Fin 3 × Option (Option (Fin 7))) : M := A (p.1.castAdd 4,p.2)

theorem rows_independent (hi : AlgebraicIndependent k A) :
    AlgebraicIndependent k (threeRows A) := by
  apply hi.comp (fun p : Fin 3 × Option (Option (Fin 7)) => (p.1.castAdd 4,p.2))
  rintro ⟨i,l⟩ ⟨j,r⟩ h
  exact Prod.ext (Fin.ext (congrArg (fun p : Fin 7 × Option (Option (Fin 7)) => p.1.val) h))
    (congrArg (fun p : Fin 7 × Option (Option (Fin 7)) => p.2) h)

theorem rows_solutions (A : Fin 7 × Option (Option (Fin 7)) → M)
    (V : Matrix (Fin 7) (Fin 7) k) (q : k) :
    coneSolutions 4 (chartForms V q) (threeRows A) none =
      affinePoints A (changeMatrix M V) (algebraMap k M q) := by
  ext x
  have he (p) : aeval x (chartForms V q p) =
      affineCoordinates (changeMatrix M V) (algebraMap k M q) x p :=
    congrFun (chart_eval V q x) p
  simp only [coneSolutions,Set.mem_setOf,Meets,threeRows,he,affine_expand,affinePoints,
    show affineCoordinates (changeMatrix M V) (algebraMap k M q) x none = 1 from rfl,
    ne_eq,one_ne_zero,not_false_eq_true,true_and]

theorem rows_count [CharZero k] [IsAlgClosed M] (hi : AlgebraicIndependent k A)
    (hv : IsUnit V.det) (q : k) :
    Finite (coneSolutions 4 (chartForms V q) (threeRows A) none) ∧
    Nat.card (coneSolutions 4 (chartForms V q) (threeRows A) none) = 24 := by
  rw [rows_solutions]
  exact affine_count hi (change_regular M hv) (fun i j => (⊥ : IntermediateField k M).algebraMap_mem (V i j))
    ((⊥ : IntermediateField k M).algebraMap_mem q)

end Septic.CurveIndex
