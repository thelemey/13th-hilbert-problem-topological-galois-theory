import Septic.CurveIndexSurfaceFullRank
import Septic.CurveIndexSurfaceTransport
import Septic.CostConeMoments

/-! Записка 04. §7. Идеал всех соотношений и перенос между точками полной размерности. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}
variable {P : Ideal (RootRing k (m+r))}
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {M : Type} [Field M] [Algebra k M] {z w : Fin (m+r) → M}

theorem coordinate_rank {ι : Type} (k : Type) [Field k] [Algebra k M] (z : ι → M) :
    Algebra.trdeg k (adjoin k (Set.range z)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval z : MvPolynomial ι k →ₐ[k] M)) := by
  let B := Algebra.adjoin k (Set.range z)
  let D := adjoin k (Set.range z)
  have he := trdeg_add_eq k B (A:=D)
  rw [trdeg_eq_zero (R:=B),add_zero] at he
  rw [← he,(Ideal.quotientKerEquivRange (aeval z : MvPolynomial ι k →ₐ[k] M)).trdeg_eq]
  unfold B
  rw [Algebra.adjoin_range_eq_range_aeval]

theorem cone_generic [CharZero M] (hc : (coneIdeal k m r).IsPrime) (hz : Moments m z)
    (hd : (r : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range z))) :
    RingHom.ker (aeval z : RootRing k (m+r) →ₐ[k] M) = coneIdeal k m r := by
  rw [coordinate_rank] at hd
  haveI := RingHom.ker_isPrime (aeval z : RootRing k (m+r) →ₐ[k] M)
  exact cone_full_rank hc ((cone_moments (k:=k) (m:=m) (r:=r) z).mpr hz) hd

theorem cone_conjugate [CharZero M] (hc : (coneIdeal k m r).IsPrime)
    (hz : Moments m z) (hw : Moments m w)
    (hd : (r : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range z)))
    (he : (r : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range w))) :
    ∃ f : adjoin k (Set.range z) →ₐ[k] M,
      ∀ i (a : adjoin k (Set.range z)), a.val = z i → f a = w i := by
  apply transfer_tuple
  intro p
  rw [← RingHom.mem_ker,← RingHom.mem_ker,cone_generic hc hz hd,cone_generic hc hw he]

end Septic.CurveIndex
