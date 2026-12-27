import Septic.NormalizedPlace
import Septic.AdicLocal

/-! Записки 45–46. Центр сюръективного нормирования на
дедекиндовом кольце определяет само нормирование. -/
namespace Septic
open IsDedekindDomain
open scoped WithZero
variable {R M : Type} [CommRing R] [IsDedekindDomain R] [Field M]
    [Algebra R M] [IsFractionRing R M] {P : HeightOneSpectrum R}
    {v : Valuation M ℤᵐ⁰}
open IsLocalRing

theorem adic_injective : Function.Injective (fun P : HeightOneSpectrum R => P.valuation M) := by
  intro P Q h
  change P.valuation M = Q.valuation M at h
  have he : P.asIdeal = Q.asIdeal := by
    ext x
    rw [← P.valuation_lt_one_iff_mem (K := M),← Q.valuation_lt_one_iff_mem (K := M),h]
  exact HeightOneSpectrum.ext he

theorem adic_of_center (hv : Function.Surjective v)
    (hr : ∀ a : R, v (algebraMap R M a) ≤ 1)
    (hp : ∀ a : R, v (algebraMap R M a) < 1 → a ∈ P.asIdeal) :
    P.valuation M = v := by
  apply normalized_unique (P.valuation_surjective M) hv
  intro x hx
  obtain ⟨c,hc,d,rfl⟩ := adic_local hx
  have he : v (algebraMap R M c) = 1 :=
    le_antisymm (hr c) (le_of_not_gt fun h => hc (hp _ h))
  rw [v.map_div,he,div_one]
  exact hr _

theorem adic_center (hv : Function.Surjective v)
    (hr : ∀ a : R, v (algebraMap R M a) ≤ 1) {u : R} (hu : u ≠ 0)
    (hx : v (algebraMap R M u) < 1) :
    ∃ P : HeightOneSpectrum R, u ∈ P.asIdeal ∧ P.valuation M = v := by
  let f := (algebraMap R M).codRestrict v.valuationSubring.toSubring hr
  let I := (maximalIdeal v.valuationSubring).comap f
  have hi (a : R) : a ∈ I ↔ v (algebraMap R M a) < 1 :=
    by
      change f a ∈ maximalIdeal v.valuationSubring ↔ _
      rw [v.mem_maximalIdeal_iff]
      rfl
  have he : I ≠ ⊥ := fun h => hu ((Ideal.mem_bot.mp (h ▸ ((hi u).mpr hx))))
  let P : HeightOneSpectrum R := ⟨I,by infer_instance,he⟩
  exact ⟨P,(hi u).mpr hx,adic_of_center hv hr (fun a => (hi a).mpr)⟩

end Septic
