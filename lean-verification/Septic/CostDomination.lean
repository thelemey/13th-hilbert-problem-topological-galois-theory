import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-! Записка 60. §4. Каждая компонента прообраза неприводимого замкнутого множества при конечном групповом факторе доминирует над ним. -/
namespace Septic.Cost
open scoped Pointwise
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G R]
    [SMulCommClass G A R] [Algebra.IsInvariant A R G]

include G in
theorem dominates (hf : Function.Injective (algebraMap A R))
    (J : Ideal A) [J.IsPrime] {P : Ideal R} (hp : P ∈ (Ideal.map (algebraMap A R) J).minimalPrimes) :
    P.under A = J := by
  letI : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  haveI : P.IsPrime := hp.1.1
  have hl : J ≤ P.under A := Ideal.map_le_iff_le_comap.mp hp.1.2
  obtain ⟨Q,_,hQ,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral J (⊥ : Ideal R)
    (by rw [Ideal.comap_bot_of_injective _ hf];exact bot_le)
  obtain ⟨T,ht,hT,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (P.under A) Q
    (by rw [hq];exact hl)
  obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A R G T P he
  have ha : g • Q ≤ P := hg.symm ▸ (Ideal.pointwise_smul_le_pointwise_smul_iff (a:=g)).mpr ht
  have hc : (g • Q : Ideal R).under A = J := (Ideal.under_smul A Q g).trans hq
  have hb : P ≤ g • Q := hp.2 ⟨hQ.smul g,Ideal.map_le_iff_le_comap.mpr hc.ge⟩ ha
  exact le_antisymm ((Ideal.comap_mono hb).trans hc.le) hl

end Septic.Cost
