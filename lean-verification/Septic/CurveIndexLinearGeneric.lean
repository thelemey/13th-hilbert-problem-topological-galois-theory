import Septic.CurveIndexLinearRelations
import Septic.CurveIndexSurfaceGeneric
import Septic.PriceDrop

/-! Записка 04. §7, лемма 4. Полнота соотношений точки максимальной трансцендентной степени. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open MvPolynomial Cardinal
open scoped Classical
variable {k I : Type} [Field k] {r : ℕ} {P : Ideal (MvPolynomial I k)}
open IntermediateField
variable {M : Type} [Field M] [Algebra k M] {z w : I → M}

theorem variety_bound (h : P ≤ RingHom.ker (aeval z))
    (hd : Algebra.trdeg k (MvPolynomial I k ⧸ P) ≤ r) :
    Algebra.trdeg k (adjoin k (Set.range z)) ≤ r := by
  rw [coordinate_rank]
  exact (trdeg_le_of_surjective (Ideal.Quotient.factorₐ k h)
    (Ideal.Quotient.factor_surjective h)).trans hd

theorem variety_generic [P.IsPrime] (h : P ≤ RingHom.ker (aeval z))
    (hd : Algebra.trdeg k (MvPolynomial I k ⧸ P) ≤ r)
    (hr : (r : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range z))) :
    RingHom.ker (aeval z : MvPolynomial I k →ₐ[k] M) = P := by
  let Q := RingHom.ker (aeval z : MvPolynomial I k →ₐ[k] M)
  letI : Q.IsPrime := RingHom.ker_isPrime _
  have hi : Function.Injective (Ideal.Quotient.factorₐ k h) := by
    by_contra hn
    rw [coordinate_rank] at hr
    exact (Price.strict_drop _ (Ideal.Quotient.factor_surjective h) hn
      (hd.trans_lt (nat_lt_aleph0 r))).not_ge (hd.trans hr)
  apply le_antisymm _ h
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

theorem variety_conjugate [P.IsPrime] (h : P ≤ RingHom.ker (aeval z))
    (hw : P ≤ RingHom.ker (aeval w)) (hd : Algebra.trdeg k (MvPolynomial I k ⧸ P) ≤ r)
    (hr : (r : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range z)))
    (hs : (r : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range w))) :
    ∃ f : adjoin k (Set.range z) →ₐ[k] M,
      ∀ i (a : adjoin k (Set.range z)), a.val = z i → f a = w i := by
  apply transfer_tuple
  intro p
  rw [← RingHom.mem_ker,← RingHom.mem_ker,variety_generic h hd hr,variety_generic hw hd hs]

end Septic.CurveIndex
