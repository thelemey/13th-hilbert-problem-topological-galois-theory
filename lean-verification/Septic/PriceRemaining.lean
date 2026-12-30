import Septic.PriceSmallExponents
import Septic.PriceSmallNumbers

/-! Записка 58. §§5–8. Численные ограничения на возможное нарушение (3). -/
namespace Septic.Price
open Equiv Monoid
open scoped Classical
variable {G : Type} [Group G] {m : ℕ}

/-- Ветви, требующие геометрического исключения. -/
inductive Remaining (G : Type) [Group G] (m : ℕ) : Prop where
  | small (hb : Nat.card G ≤ 120) (hl : 30*m < Nat.card G) (hm : m ≤ 2)
  | plane (hb : Nat.card G = 168) (hm : m = 2)
  | pair (e : G ≃* (Perm (Fin 2) × Perm (Fin 5))) (hm : m = 4)
  | altSix (e : G ≃* alternatingGroup (Fin 6)) (hm : m = 6)
  | symSix (e : G ≃* Perm (Fin 6)) (hm : m = 12)
  | altSeven (e : G ≃* A7) (hd : 6 ∣ m) (hm : m < 60)
  | symSeven (e : G ≃* Perm Label) (hd : 12 ∣ m) (hm : m < 120)

theorem Remaining.pull {J : Type} [Group J] (e : G ≃* J) (h : Remaining J m) :
    Remaining G m := by
  have he := Nat.card_congr e.toEquiv
  cases h with
  | small hb hl hm => exact .small (by rw [he];exact hb) (by rw [he];exact hl) hm
  | plane hb hm => exact .plane (he.trans hb) hm
  | pair f hm => exact .pair (e.trans f) hm
  | altSix f hm => exact .altSix (e.trans f) hm
  | symSix f hm => exact .symSix (e.trans f) hm
  | altSeven f hd hm => exact .altSeven (e.trans f) hd hm
  | symSeven f hd hm => exact .symSeven (e.trans f) hd hm

theorem six_restriction (H : Subgroup (Perm (Fin 6))) (hp : 0 < m)
    (hl : 30*m < Nat.card H) (hd : Nat.card H ∣ m*exponent H) : Remaining H m := by
  have he : exponent H ∣ 60 := by
    rw [← exp_s6]
    exact exponent_dvd_of_monoidHom H.subtype H.subtype_injective
  have hw := hd.trans (Nat.mul_dvd_mul_left m he)
  by_cases hb : Nat.card H ≤ 120
  · have hh := H.card_subgroup_dvd_card
    rw [Nat.card_perm,Nat.card_fin] at hh
    exact .small hb hl (by
      by_contra! h
      exact small_six hh h hb hl hw)
  rcases large_six (Nat.card_fin 6) H (lt_of_not_ge hb) with ⟨ht,hc⟩|⟨ht,hc⟩
  · rw [hc] at hw
    exact .symSix ((MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv) (by omega)
  rw [hc] at hw
  exact .altSix (MulEquiv.subgroupCongr ht) (by omega)

end Septic.Price
