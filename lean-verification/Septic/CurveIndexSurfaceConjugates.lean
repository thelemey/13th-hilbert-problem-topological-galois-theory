import Septic.CurveIndexSurfaceFixed
import Septic.CurveIndexSurfaceGeneric
import Septic.CurveIndexSurfaceDimension

/-! Записка 04. §7. Все точки общего аффинного сечения конуса сопряжены над полем матрицы. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions Cost
open scoped Classical IntermediateField TensorProduct
variable {k M J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {m r : ℕ} {A : Fin r × J → M} {z w : Fin (m+r) → M}
    {H : J → MvPolynomial (Fin (m+r)) k} {j : J}

theorem Meets.conjugates [CharZero M] [IsAlgClosed M]
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hw : Meets H A w) (hj' : aeval w (H j) ≠ 0)
    (hz : Moments m z) (hw' : Moments m w) (hi : AlgebraicIndependent k A)
    (hp : ∀ D : IntermediateField k M, IsAlgClosed D → (coneIdeal D m r).IsPrime) :
    ∃ f : fullPoint k A z →ₐ[cutBase k A] M, f ∘ innerPoint (cutBase k A) z = w := by
  let B := adjoin k (Set.range (offColumn A j))
  let C := algebraicClosure B M
  let D := C.restrictScalars k
  have hc : IsAlgClosed D :=
    (IsAlgClosed.algebraicClosure_eq_bot_iff _ M).mp (algebraicClosure.algebraicClosure_eq_bot B M)
  have he : AlgebraicIndependent D (slopeBlock A j) :=
    (column_independent hi j).algebraicClosure
  have hd (p) : offColumn A j p ∈ D :=
    C.algebraMap_mem (⟨_,subset_adjoin _ _ (Set.mem_range_self p)⟩ : B)
  have hu := h.column_rank hj hd he
  have hv := hw.column_rank hj' hd he
  rw [mk_fin] at hu hv
  obtain ⟨f,hf⟩ := cone_conjugate (hp D hc) hz hw' hu hv
  exact h.fixed hj hw hj' hd f hf

theorem surface_conjugates [CharZero M] [IsAlgClosed M]
    {A : Fin 3 × J → M} {z w : Fin 7 → M} {H : J → MvPolynomial (Fin 7) k}
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hw : Meets H A w) (hj' : aeval w (H j) ≠ 0)
    (hz : Moments 4 z) (hw' : Moments 4 w) (hi : AlgebraicIndependent k A) :
    ∃ f : fullPoint k A z →ₐ[cutBase k A] M, f ∘ innerPoint (cutBase k A) z = w := by
  refine Meets.conjugates (m:=4) (r:=3) h hj hw hj' hz hw' hi ?_
  intro D hD
  letI : CharZero D := by
    constructor
    intro n m he
    have hh := congrArg D.val he
    rw [map_natCast,map_natCast] at hh
    exact Nat.cast_injective (R:=M) hh
  exact surface_prime D

end Septic.CurveIndex
