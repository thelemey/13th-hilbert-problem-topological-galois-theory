import Septic.PriceSplitPerms
import Septic.PriceSevenEven

/-! Записка 58. §6. Большие нетранзитивные группы и стабилизаторы подмножеств. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem short_orbit (hn : ¬ IsPretransitive H Label) :
    ∃ a : Label, (orbit H a).ncard ≤ 3 := by
  by_contra! h
  apply hn
  constructor
  intro a b
  rw [← mem_orbit_iff]
  by_contra hab
  have hs : orbit H b ⊆ (orbit H a)ᶜ := by
    intro x hx ha
    exact hab (orbit_eq_iff.mp ((orbit_eq_iff.mpr hx).symm.trans (orbit_eq_iff.mpr ha)))
  have he := (orbit H a).ncard_add_ncard_compl
  rw [Nat.card_fin] at he
  have hsub := Set.ncard_le_ncard hs
  have hap := h a
  have := h b
  omega

theorem over_half {G : Type*} [Group G] {K J : Subgroup G} [Finite J]
    (hl : K ≤ J) (hb : Nat.card J < 2 * Nat.card K) : K = J := by
  apply Subgroup.eq_of_le_of_card_ge hl
  obtain ⟨m,hm⟩ := Subgroup.card_dvd_of_le hl
  have hu : m ≤ 1 := by
    by_contra! hu
    have := Nat.mul_le_mul_right (Nat.card K) (show 2 ≤ m by omega)
    rw [mul_comm m] at this
    omega
  rw [hm]
  simpa only [mul_one] using Nat.mul_le_mul_left (Nat.card K) hu

theorem large_intransitive (hn : ¬ IsPretransitive H Label) (hh : 120 < Nat.card H) :
    (∃ a : Label, ∀ g : H, g • a = a) ∨
    (∃ s : Set Label, s.ncard = 2 ∧ H = splitPerms s ∧ Nat.card H = 240) ∨
    (∃ s : Set Label, s.ncard = 3 ∧ H = splitPerms s ∧ Nat.card H = 144) := by
  obtain ⟨a,ha⟩ := short_orbit hn
  let s := orbit H a
  have hp : 0 < s.ncard := (Set.ncard_pos (Set.toFinite s)).mpr ⟨a,mem_orbit_self a⟩
  have hl : H ≤ splitPerms s := orbit_split H a
  have hc := split_card s
  rw [Nat.card_fin] at hc
  change s.ncard ≤ 3 at ha
  have hm : s.ncard = 1 ∨ s.ncard = 2 ∨ s.ncard = 3 := by omega
  rcases hm with he|he|he
  · obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp he
    have ht (x : Label) (hx : x ∈ s) : x = b := Set.mem_singleton_iff.mp (hb ▸ hx)
    exact Or.inl ⟨a,fun g => (ht _ (mem_orbit a g)).trans (ht _ (mem_orbit_self a)).symm⟩
  · rw [he] at hc
    change Nat.card (splitPerms s) = 240 at hc
    have h := over_half hl (by omega)
    exact Or.inr (Or.inl ⟨s,he,h,by rw [h,hc]⟩)
  rw [he] at hc
  change Nat.card (splitPerms s) = 144 at hc
  have h := over_half hl (by omega)
  exact Or.inr (Or.inr ⟨s,he,h,by rw [h,hc]⟩)

end Septic.Price
