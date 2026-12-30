import Septic.PriceSevenNormalizer
import Mathlib.GroupTheory.Sylow

/-! Записка 58. §6. Остаток порядка группы по модулю 49 определяет размер нормализатора. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem normalizer_mod_seven {P : Subgroup H} (hp : Nat.card P = 7) :
    Nat.card P.normalizer = Nat.card H % 49 ∧ Nat.card H % 49 ∣ 42 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hc (Q : Subgroup H) : Nat.card Q = Nat.card (Q.map H.subtype) :=
    Nat.card_congr (Q.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  have hd : Nat.card P.normalizer ∣ 42 := by
    rw [hc,← seven_normalizer ((hc P).symm.trans hp)]
    exact Subgroup.card_dvd_of_le (Subgroup.le_normalizer_map H.subtype)
  have he : Nat.card P.normalizer % 49 = Nat.card H % 49 :=
    Sylow.card_normalizer_modEq_card (p:=7) (n:=1) hp
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd) (by decide))] at he
  exact ⟨he,he ▸ hd⟩

theorem seven_residue (hd : 7 ∣ Nat.card H) : Nat.card H % 49 ∣ 42 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 7 hd
  exact (normalizer_mod_seven ((Nat.card_zpowers g).trans hg)).2

theorem seven_normalizer_even {P : Subgroup A7} (hp : Nat.card P = 7) :
    Nat.card P.normalizer = 21 := by
  rw [(normalizer_mod_seven hp).1,A7,nat_card_alternatingGroup,Nat.card_fin]
  decide

theorem no_order_84 (H : Subgroup (Perm Label)) : Nat.card H ≠ 84 := by
  intro hc
  have h := seven_residue (H:=H) (by rw [hc];decide)
  rw [hc] at h
  exact (by decide : ¬ 84 % 49 ∣ 42) h

end Septic.Price
