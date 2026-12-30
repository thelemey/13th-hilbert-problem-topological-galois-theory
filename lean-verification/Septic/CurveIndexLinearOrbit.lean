import Septic.CurveIndexSurfaceFixed
import Septic.CurveIndexSurfaceFreeColumn
import Septic.CurveIndexLinearGeneric
import Septic.CurveIndexLinearBound

/-! Записка 04. §7, лемма 4. Все решения общего сечения аффинного многообразия сопряжены. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
variable {C₀ : Type} [Field C₀] [Algebra C₀ M] {P : Ideal (MvPolynomial U C₀)} {r : ℕ}

omit [Fintype I] in
theorem Meets.variety_orbit [Finite U] [IsAlgClosed C₀] [IsAlgClosed M]
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0) (hw : Meets H A w) (hj' : aeval w (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) (hr : #I = r) (hp : P.IsPrime)
    (hd : BoundedCoordinates r (vanishingIdeal F (zeroLocus M P)))
    (hz : z ∈ zeroLocus M P) (hy : w ∈ zeroLocus M P) :
    ∃ f : fullPoint k A z →ₐ[cutBase k A] M, f ∘ innerPoint (cutBase k A) z = w := by
  let D := adjoin k (Set.range (offColumn A j))
  have he := column_independent hi j
  have ha (p) : offColumn A j p ∈ D := subset_adjoin _ _ (Set.mem_range_self p)
  have hu := h.column_rank hj ha he
  have hv := hw.column_rank hj' ha he
  rw [hr] at hu hv
  letI : Algebra F D := ((algebraMap k D).comp (algebraMap F k)).toAlgebra
  letI : IsScalarTower F D M := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F k M];rfl
  letI := geometric_vanishing D (M:=M) hp
  obtain ⟨f,hf⟩ := variety_conjugate (point_relations hz) (point_relations hy)
    (geometric_bound hp hd) hu hv
  exact h.fixed hj hw hj' ha f hf

end Septic.CurveIndex
