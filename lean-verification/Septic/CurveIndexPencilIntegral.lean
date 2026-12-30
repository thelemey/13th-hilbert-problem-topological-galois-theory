import Septic.CurveIndexPencilPrime
import Septic.CurveIndexOrbitMoments
import Septic.CurveIndexOrbitFinite

/-! Записка 04. §§4, 7. Целостность обоих конусов степенных сумм и размерность два. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {j d : ℕ} {I : Ideal (RootVars k)}

theorem moment_prime (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hj : j = 1 ∨ j = 2) : (momentIdeal k j).IsPrime := by
  rw [moment_ideal_eq k hj]
  exact sparse_prime k hj

theorem affine_parameters (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hj : j = 1 ∨ j = 2) :
    AlgebraicIndependent k (universalPair k j) ∧
    Module.Finite (Algebra.adjoin k (Set.range (universalPair k j))) (RootQuotient k j) ∧
    Algebra.trdeg k (RootQuotient k j) = 2 := by
  letI : (sparseIdeal k j).IsPrime := sparse_prime k hj
  obtain ⟨L,t,u,_,m⟩ := pencil_exists k hj
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have he := scale_equation hj m.lift_injective (fun i => (pencil_at m.roots i).lift_root hj m.ne)
  have hi := universal_independent hj he (scaled_independent hj m.trans)
  exact ⟨hi,universal_finite hj,universal_dimension hj hi⟩

theorem moment_dimension (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hj : j = 1 ∨ j = 2) :
    Algebra.trdeg k (RootVars k ⧸ momentIdeal k j) = 2 := by
  rw [moment_ideal_eq k hj]
  exact (affine_parameters k hj).2.2

end Septic.CurveIndex
