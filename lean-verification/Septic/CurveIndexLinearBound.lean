import Septic.CurveIndexLinearVanishing
import Septic.CurveIndexLinearRelations
import Mathlib.RingTheory.MvPolynomial.Tower

/-! Записка 04. §7, лемма 4. Перенос конечного набора соотношений на произвольное расширение констант. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open MvPolynomial Cardinal
open scoped Classical
variable {k I : Type} [Field k] {r : ℕ} {P : Ideal (MvPolynomial I k)}
open IntermediateField
variable {M : Type} [Field M] [Algebra k M] {z w : I → M}

variable {F D : Type} [Field F] [Field D] [Algebra F M] [Algebra D M]

theorem bounded_extend [Algebra F D] [IsScalarTower F D M] {S : Set (I → M)}
    (h : BoundedCoordinates r (vanishingIdeal F S)) :
    BoundedCoordinates r (vanishingIdeal D S) := by
  intro t
  obtain ⟨p,hp,he⟩ := h t
  refine ⟨MvPolynomial.map (algebraMap F D) p,
    (map_ne_zero_iff _ (MvPolynomial.map_injective (f:=algebraMap F D) (algebraMap F D).injective)).mpr hp,?_⟩
  intro x hx
  rw [aeval_rename,aeval_map_algebraMap]
  rw [mem_vanishingIdeal_iff] at he
  simpa only [aeval_rename] using he x hx

theorem point_relations {S : Set (I → M)} (hz : z ∈ S) :
    vanishingIdeal D S ≤ RingHom.ker (aeval z) :=
  fun _ h => (mem_vanishingIdeal_iff.mp h) z hz

theorem geometric_bound [Finite I] [IsAlgClosed k] [IsAlgClosed M]
    [Algebra F D] [IsScalarTower F D M] (hp : P.IsPrime)
    (h : BoundedCoordinates r (vanishingIdeal F (zeroLocus M P))) :
    Algebra.trdeg D (MvPolynomial I D ⧸ vanishingIdeal D (zeroLocus M P)) ≤ r := by
  letI := geometric_vanishing D (M:=M) hp
  exact bounded_coordinates.mp (bounded_extend h)

end Septic.CurveIndex
