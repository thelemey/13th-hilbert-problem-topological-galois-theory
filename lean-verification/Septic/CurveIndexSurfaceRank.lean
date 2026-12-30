import Septic.CurveIndexSurfaceConjugates
import Septic.CurveIndexSurfaceFreeColumn

/-! Записка 04. §7. Точная трансцендентная степень точки общего сечения конуса. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions Cost
open scoped Classical IntermediateField TensorProduct
variable {k M J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {m r : ℕ} {A : Fin r × J → M} {z w : Fin (m+r) → M}
    {H : J → MvPolynomial (Fin (m+r)) k} {j : J}

omit [Fintype J] in
theorem cone_bound [CharZero M] (k : Type) [Field k] [Algebra k M] (hz : Moments m z) :
    Algebra.trdeg k (adjoin k (Set.range z)) ≤ (r : Cardinal) := by
  let P := RingHom.ker (aeval z : RootRing k (m+r) →ₐ[k] M)
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have he : coneIdeal k m r ≤ P := (cone_moments (k:=k) (m:=m) (r:=r) z).mpr hz
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_minimalPrimes_le he
  rw [coordinate_rank,← (cone_dimension hQ).2]
  exact trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hq) (Ideal.Quotient.factor_surjective hq)

theorem Meets.cone_rank [CharZero M] (h : Meets H A z)
    (hj : aeval z (H j) ≠ 0) (hz : Moments m z) (hi : AlgebraicIndependent k A) :
    Algebra.trdeg k (adjoin k (Set.range z)) = (r : Cardinal) := by
  apply le_antisymm (cone_bound k hz)
  rw [← mk_fin]
  exact h.rank_lower hj hi

end Septic.CurveIndex
