import Mathlib.RingTheory.Nullstellensatz

/-! Записка 04. §7, лемма 4. Специализация произвольной точки в точку над константами с сохранением неравенства. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k E I J H G : Type} [Field k] [Field E] [Algebra k E]

theorem jet_specialize [Finite J] [IsAlgClosed k] {z : J → E}
    {p : MvPolynomial J k} (hp : aeval z p ≠ 0) :
    ∃ y : J → k, eval y p ≠ 0 ∧ ∀ q : MvPolynomial J k, aeval z q = 0 → eval y q = 0 := by
  let P := RingHom.ker (aeval z : MvPolynomial J k →ₐ[k] E)
  have he : vanishingIdeal k (zeroLocus k P) = P := by
    letI : P.IsPrime := RingHom.ker_isPrime _
    simp
  by_contra! h
  apply hp
  change p ∈ P
  rw [← he]
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  by_contra hn
  obtain ⟨q,hq,hq'⟩ := h y hn
  exact hq' ((mem_zeroLocus_iff.mp hy) q hq)

end Septic.CurveIndex
