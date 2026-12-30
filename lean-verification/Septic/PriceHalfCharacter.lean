import Septic.PriceTwoDimensional
import Septic.TameCharacter

/-! Записка 58. §5. Определитель инволюции и подгруппа индекса два. -/
namespace Septic.Price
open Equiv Matrix
open scoped Classical
variable {k G : Type} [Field k] [Group G]

theorem half_character [Finite G] (χ : G →* k) {t : G} (ht : orderOf t = 2)
    (hn : χ t ≠ 1) : ∃ J : Subgroup G, J.index = 2 := by
  let ψ := χ.toHomUnits
  let P := ψ.range
  letI : Finite P := Finite.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  letI : IsCyclic P := isCyclic_of_subgroup_isDomain
    ((Units.coeHom k).comp P.subtype) (Units.val_injective.comp P.subtype_injective)
  have he : orderOf (ψ.rangeRestrict t) = 2 := by
    apply orderOf_eq_prime
    · have h := pow_orderOf_eq_one t
      rw [ht] at h
      rw [← map_pow,h,map_one]
    intro h
    exact hn (congrArg (fun u : P => (u.val : k)) h)
  have hd : 2 ∣ Nat.card P := he ▸ orderOf_dvd_natCard (ψ.rangeRestrict t)
  let L := (powMonoidHom 2 : P →* P).range
  refine ⟨L.comap ψ.rangeRestrict,?_⟩
  rw [Subgroup.index_comap_of_surjective _ ψ.rangeRestrict_surjective]
  exact (IsCyclic.index_powMonoidHom_range (G:=P) 2).trans (Nat.gcd_eq_right hd)

theorem scalar_of_no_half [CharZero k] [Finite G] (h : ∀ J : Subgroup G, J.index ≠ 2)
    {t : G} (ht : orderOf t = 2) (f : G →* Matrix (Fin 2) (Fin 2) k) :
    f t = f t 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) := by
  apply scalar_involution
  · by_contra hn
    obtain ⟨J,hj⟩ := half_character (detMonoidHom.comp f) ht hn
    exact h J hj
  have he := pow_orderOf_eq_one t
  rw [ht] at he
  rw [← map_mul,← pow_two,he,map_one]

end Septic.Price
