import Septic.PriceSymmetric
import Septic.PriceSevenCases

/-! Записка 58. §§5–8. Экспоненты четырёх больших групп и двух стабилизаторов. -/
namespace Septic.Price
open Equiv Equiv.Perm Monoid
open scoped Classical

theorem prime_exponent {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ Nat.card G) : p ∣ exponent G := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hd
  rw [← hg]
  exact order_dvd_exponent g

private theorem four_6 : 4 ∣ exponent (alternatingGroup (Fin 6)) := by
  let g : Perm (Fin 6) := swap 0 1 * swap 0 2 * swap 0 3 * swap 4 5
  have hg : g ∈ alternatingGroup (Fin 6) := by
    rw [mem_alternatingGroup]
    unfold g
    simp only [map_mul,sign_swap (by decide : (0 : Fin 6) ≠ 1),
      sign_swap (by decide : (0 : Fin 6) ≠ 2),sign_swap (by decide : (0 : Fin 6) ≠ 3),
      sign_swap (by decide : (4 : Fin 6) ≠ 5)]
    decide
  have ho : orderOf g = 4 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=1)
    · intro he
      have hh := Equiv.congr_fun he 0
      exact (by unfold g;decide +kernel : (g^2) 0 ≠ 0) hh
    · apply Perm.ext
      unfold g
      decide +kernel
  have he := order_dvd_exponent (⟨g,hg⟩ : alternatingGroup (Fin 6))
  rw [← Subgroup.orderOf_coe] at he
  rw [← ho]
  exact he

theorem exp_s6 : exponent (Perm (Fin 6)) = 60 := by
  rw [symmetric_exponent]
  decide +kernel

theorem exp_a6 : exponent (alternatingGroup (Fin 6)) = 60 := by
  apply Nat.dvd_antisymm
  · rw [← exp_s6]
    exact exponent_dvd_of_monoidHom _ (alternatingGroup (Fin 6)).subtype_injective
  have h3 := prime_exponent (G:=alternatingGroup (Fin 6)) (show Nat.Prime 3 by decide)
    (by rw [nat_card_alternatingGroup,Nat.card_fin];decide)
  have h5 := prime_exponent (G:=alternatingGroup (Fin 6)) (show Nat.Prime 5 by decide)
    (by rw [nat_card_alternatingGroup,Nat.card_fin];decide)
  have h60 := (show Nat.Coprime 12 5 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd four_6 h3) h5
  exact h60

private theorem four_7 : 4 ∣ exponent (alternatingGroup (Fin 7)) := by
  let g : Perm (Fin 7) := swap 0 1 * swap 0 2 * swap 0 3 * swap 4 5
  have hg : g ∈ alternatingGroup (Fin 7) := by
    rw [mem_alternatingGroup]
    unfold g
    simp only [map_mul,sign_swap (by decide : (0 : Fin 7) ≠ 1),
      sign_swap (by decide : (0 : Fin 7) ≠ 2),sign_swap (by decide : (0 : Fin 7) ≠ 3),
      sign_swap (by decide : (4 : Fin 7) ≠ 5)]
    decide
  have ho : orderOf g = 4 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=1)
    · intro he
      have hh := Equiv.congr_fun he 0
      exact (by unfold g;decide +kernel : (g^2) 0 ≠ 0) hh
    · apply Perm.ext
      unfold g
      decide +kernel
  have he := order_dvd_exponent (⟨g,hg⟩ : alternatingGroup (Fin 7))
  rw [← Subgroup.orderOf_coe] at he
  rw [← ho]
  exact he

theorem exp_s7 : exponent (Perm (Fin 7)) = 420 := by
  rw [symmetric_exponent]
  decide +kernel

theorem exp_a7 : exponent (alternatingGroup (Fin 7)) = 420 := by
  apply Nat.dvd_antisymm
  · rw [← exp_s7]
    exact exponent_dvd_of_monoidHom _ (alternatingGroup (Fin 7)).subtype_injective
  have h3 := prime_exponent (G:=alternatingGroup (Fin 7)) (show Nat.Prime 3 by decide)
    (by rw [nat_card_alternatingGroup,Nat.card_fin];decide)
  have h5 := prime_exponent (G:=alternatingGroup (Fin 7)) (show Nat.Prime 5 by decide)
    (by rw [nat_card_alternatingGroup,Nat.card_fin];decide)
  have h60 := (show Nat.Coprime 12 5 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd four_7 h3) h5
  have h7 := prime_exponent (G:=alternatingGroup (Fin 7)) (show Nat.Prime 7 by decide)
    (by rw [nat_card_alternatingGroup,Nat.card_fin];decide)
  exact (show Nat.Coprime 60 7 by decide).mul_dvd_of_dvd_of_dvd h60 h7

theorem exp_pair : exponent (Perm (Fin 2) × Perm (Fin 5)) = 60 := by
  rw [exponent_prod,symmetric_exponent,symmetric_exponent]
  decide +kernel

theorem exp_triple : exponent (Perm (Fin 3) × Perm (Fin 4)) = 12 := by
  rw [exponent_prod,symmetric_exponent,symmetric_exponent]
  decide +kernel

theorem exp_168 {H : Subgroup (Perm Label)} (hh : Nat.card H = 168) : exponent H ∣ 84 := by
  have h1 : exponent H ∣ 168 := by rw [← hh];exact Group.exponent_dvd_nat_card
  have h2 : exponent H ∣ 420 := by
    rw [← exp_a7]
    exact exponent_dvd_of_monoidHom _ (Subgroup.inclusion_injective (order_168_even hh))
  exact Nat.dvd_gcd h1 h2

end Septic.Price
