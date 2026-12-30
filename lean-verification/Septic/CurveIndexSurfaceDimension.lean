import Septic.CurveIndexSurfacePrime
import Septic.CostConeMoments
import Septic.CurveIndexSurfaceMoments

/-! Записка 04. §7. Размерность конуса поверхности и независимость трёх последних коэффициентов. -/
namespace Septic.CurveIndex
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}

theorem surface_parameters (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    AlgebraicIndependent k (lastCoeffs (m:=4) (r:=3) (coneIdeal k 4 3)) ∧
    Algebra.trdeg k (RootRing k 7 ⧸ coneIdeal k 4 3) = 3 := by
  haveI := surface_prime k
  apply cone_dimension (m:=4) (r:=3)
  rw [Ideal.minimalPrimes_eq_subsingleton_self]
  exact Set.mem_singleton _

theorem surface_equations {M : Type} [Field M] [CharZero M] [Algebra k M] (z : Label → M) :
    coneIdeal k 4 3 ≤ RingHom.ker (aeval z) ↔ ∀ i : Fin 4, ∑ l, z l ^ (i.val+1) = 0 :=
  cone_moments (m:=4) (r:=3) z

theorem surface_sums (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    (prefixSums k 4).IsPrime ∧ Algebra.trdeg k (RootRing k 7 ⧸ prefixSums k 4) = 3 := by
  rw [prefix_sums_eq k (by decide : 4 ≤ 5)]
  exact ⟨surface_prime k,(surface_parameters k).2⟩

end Septic.CurveIndex
