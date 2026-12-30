import Septic.PriceSevenEven

/-! Записка 58. §6. Число силовских семёрок и ограничение нормализатора в A₇. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem sylow_seven_product (hd : 7 ∣ Nat.card H) :
    Nat.card (Sylow 7 H) * (Nat.card H % 49) = Nat.card H := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 7 hd
  let Q := Subgroup.zpowers g
  have hc : Nat.card Q = 7 := (Nat.card_zpowers g).trans hg
  have hi : ¬7 ∣ Q.index := by
    intro hn
    have hh := Nat.mul_dvd_mul hn (dvd_of_eq hc.symm)
    rw [Q.index_mul_card] at hh
    have he := hh.trans (H.card_subgroup_dvd_card)
    rw [Nat.card_perm,Nat.card_fin] at he
    exact (by decide : ¬ 7*7 ∣ Nat.factorial 7) he
  let P := (IsPGroup.of_card (p:=7) (n:=1) hc).toSylow hi
  rw [P.card_eq_index_normalizer,← (normalizer_mod_seven hc).1]
  exact Q.normalizer.index_mul_card

theorem seven_residue_even (ha : H ≤ A7) (hd : 7 ∣ Nat.card H) :
    Nat.card H % 49 ∣ 21 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 7 hd
  let Q := Subgroup.zpowers g
  have hc : Nat.card Q = 7 := (Nat.card_zpowers g).trans hg
  let f := Subgroup.inclusion ha
  have hf (J : Subgroup H) : Nat.card J = Nat.card (J.map f) :=
    Nat.card_congr (J.equivMapOfInjective f (Subgroup.inclusion_injective ha)).toEquiv
  rw [← (normalizer_mod_seven hc).1,hf,← seven_normalizer_even ((hf Q).symm.trans hc)]
  exact Subgroup.card_dvd_of_le (Subgroup.le_normalizer_map f)

end Septic.Price
