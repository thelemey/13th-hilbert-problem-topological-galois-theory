import Septic.PlacesTests
import Septic.PlacesTelescoping
import Septic.PlacesPrimeSupport

/-! Записка 59. §§3–4. Одновременный тест на все простые делители порядка группы разложения. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra K Ω]
open HasseWitt
variable {L E : IntermediateField K Ω} {ρ : A7 ≃* (L ≃ₐ[K] L)}
    {s : Set Ω} {V : ValuationSubring Ω}

structure LocalResult (p : ℕ) {G : Type} [Group G] (H : Subgroup G) : Prop where
  primes : Supported p H
  proper : H ≠ ⊤
  wild : IsPGroup p H
  tame : ¬ p ∣ 2520 → H = ⊥

theorem restrict_twice (L E : IntermediateField K Ω) (V : ValuationSubring Ω) :
    restrictPlace K (restrictPlace (composite L E) V) = restrictPlace K V := by
  ext x
  change algebraMap (composite L E) Ω (algebraMap K (composite L E) x) ∈ V ↔ _
  rw [← IsScalarTower.algebraMap_apply]
  rfl

theorem local_criterion (h : Tests ρ s) (ha : Approximates s E V)
    (π : A7 ≃* (composite L E ≃ₐ[E] composite L E))
    (hπ : ∀ g a, π g (toComposite L E a) = toComposite L E (ρ g a)) :
    LocalResult (ringChar (Resid (restrictPlace K V)))
      (decomposition E (restrictPlace (composite L E) V)) := by
  let M := composite L E
  let W := restrictPlace M V
  letI : Finite (M ≃ₐ[E] M) := Finite.of_equiv A7 π.toEquiv
  have hc : Nat.card (M ≃ₐ[E] M) = 2520 := (Nat.card_congr π.symm.toEquiv).trans order_A7
  rw [← restrict_twice L E V]
  have hs : Supported (ringChar (Resid (restrictPlace K W))) (decomposition E W) := by
    apply supported_of_orders
    intro σ hh hn
    obtain ⟨x,b,hb⟩ := h.difference ha π hπ σ hn
    obtain ⟨j,_⟩ := restrict_residue K W
    apply j.injective
    rw [map_natCast,map_zero]
    exact order_vanish hh hb
  exact ⟨hs,hs.proper hc,hs.pGroup,fun hn => hs.trivial (by rw [hc];exact hn)⟩

end Septic.Places
