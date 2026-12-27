import Septic.AdicCenter
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записки 45–46. Согласование целочисленного порядка с индексом
ветвления над главным идеалом. Над алгебраически замкнутым полем
вычетов все степени инерции равны единице. -/
namespace Septic
open IsDedekindDomain Ideal
open scoped WithZero
variable {A R M : Type} [CommRing A] [CommRing R] [IsDedekindDomain R] [Algebra A R]
    [Field M] [Algebra R M] [IsFractionRing R M]

theorem adic_ramification (P : HeightOneSpectrum R) {x : A}
    (hx : algebraMap A R x ≠ 0) :
    placeOrder (P.valuation M) (algebraMap R M (algebraMap A R x)) =
      (ramificationIdx (algebraMap A R) (span {x}) P.asIdeal : ℤ) := by
  obtain ⟨n,hn,_⟩ := adic_power P hx
  have he (k : ℕ) : map (algebraMap A R) (span {x}) ≤ P.asIdeal ^ k ↔ k ≤ n := by
    rw [map_span,Set.image_singleton,span_singleton_le_iff_mem,
      ← P.intValuation_le_pow_iff_mem,hn]
    change WithZero.exp (-(n : ℤ)) ≤ WithZero.exp (-(k : ℤ)) ↔ _
    rw [WithZero.exp_le_exp]
    omega
  have hr := ramificationIdx_spec ((he n).mpr le_rfl) (mt (he (n+1)).mp (by omega))
  rw [hr,placeOrder,P.valuation_of_algebraMap,hn,WithZero.log_exp,neg_neg]

def overPoint {p : Ideal A} (P : ↥(primesOverFinset p R)) : HeightOneSpectrum R :=
  ⟨P.val,Factors.isPrime p P,Factors.ne_bot p P⟩

theorem over_injective (p : Ideal A) : Function.Injective
    (fun P : ↥(primesOverFinset p R) => (overPoint P).valuation M) := by
  intro P Q h
  exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal (adic_injective h))

attribute [local instance] Ideal.Quotient.field

theorem trivial_inertia [IsDomain A] [NoZeroSMulDivisors A R] [Module.Finite A R]
    {p : Ideal A} [p.IsMaximal] (hp : p ≠ ⊥) [IsAlgClosed (A ⧸ p)]
    {P : Ideal R} (hP : P ∈ primesOverFinset p R) : inertiaDeg p P = 1 := by
  rw [← Finset.mem_coe,coe_primesOverFinset hp R] at hP
  obtain ⟨h₁,h₂⟩ := hP
  rw [inertiaDeg_algebraMap]
  let e : (A ⧸ p) ≃ₐ[A ⧸ p] (R ⧸ P) :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [← e.toLinearEquiv.finrank_eq,Module.finrank_self]

end Septic
