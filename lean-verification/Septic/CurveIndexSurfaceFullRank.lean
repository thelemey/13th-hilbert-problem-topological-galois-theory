import Septic.CurveIndexSurfaceContraction
import Septic.CostConeDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записка 04. §7. Точка полной трансцендентной степени на неприводимом конусе. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}
variable {P : Ideal (RootRing k (m+r))}

theorem finite_over_tail (hp : coneIdeal k m r ≤ P) :
    Module.Finite (Algebra.adjoin k (Set.range (lastCoeffs P))) (RootRing k (m+r) ⧸ P) := by
  let Q := RootRing k (m+r) ⧸ P
  letI : Algebra (RootRing k r) Q := (tailMap P).toAlgebra
  letI : Module.Finite (RootRing k r) Q := finite_cone hp
  apply finite_from_range (A:=RootRing k r)
  intro a
  have hh : tailMap P a ∈ Algebra.adjoin k (Set.range (lastCoeffs P)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨a,rfl⟩
  exact ⟨⟨_,hh⟩,rfl⟩

theorem cone_full_rank [P.IsPrime] (hc : (coneIdeal k m r).IsPrime)
    (hp : coneIdeal k m r ≤ P)
    (hd : (r : Cardinal) ≤ Algebra.trdeg k (RootRing k (m+r) ⧸ P)) :
    P = coneIdeal k m r := by
  letI := finite_over_tail hp
  apply cone_relations hc hp
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k
    (lastCoeffs P) (by rwa [Cardinal.mk_fin])).1

end Septic.CurveIndex
