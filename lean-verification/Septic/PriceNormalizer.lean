import Septic.PriceAffineSeven
import Mathlib.Data.Nat.Prime.Basic

/-! Записка 58. §6. Два возможных множителя и порядок произведения p⁴q. -/
namespace Septic.Price
open Equiv
variable {q p : Perm (Fin 7)} {l : ℕ}

def stepFive (x : Fin 7) := secondSeven 5 x + 1 + 1 + 1 + 1

theorem affine_five (hp : ∀ i, p i = i+1) (hq : ∀ i, q i = secondSeven 5 i) :
    orderOf (p^4*q) = 5 := by
  let f := p^4*q
  have hf (i : Fin 7) : f i = stepFive i := by
    change (p^(1+1+1+1)*q) i = _
    rw [pow_succ',pow_succ',pow_succ',pow_one]
    simp only [Perm.mul_apply,hp,hq,stepFive]
  have hid : f^5 = 1 := by
    have hc : ∀ i, stepFive (stepFive (stepFive (stepFive (stepFive i)))) = i := by decide +kernel
    apply Equiv.ext
    intro i
    change (f^(1+1+1+1+1)) i = i
    rw [pow_succ',pow_succ',pow_succ',pow_succ',pow_one]
    simp only [Perm.mul_apply,hf,hc]
  have hn : f ≠ 1 := by
    intro he
    have hy := hf 0
    rw [he,Perm.one_apply] at hy
    exact (by decide : (0 : Fin 7) ≠ stepFive 0) hy
  exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hid)).resolve_left
    (fun h => hn (orderOf_eq_one_iff.mp h))

theorem normalizer_alternative (hp : ∀ i, p i = i+1) (hc : ConjugateSeven q l)
    (h1 : q 0 = 1) (hq : q^7 = 1) (hl : l = 3 ∨ l = 5) :
    q = p ∨ orderOf (p^4*q) = 5 := by
  have ht := rebuild hc h1 hq hl
  rcases hl with rfl|rfl
  · exact Or.inl (Equiv.ext fun i => (ht i).trans (hp i).symm)
  exact Or.inr (affine_five hp ht)

theorem no_pair_336 (H : Subgroup (Perm (Fin 7))) (hb : Nat.card H = 336)
    (hp : ∀ i, p i = i+1) (hc : ConjugateSeven q l) (h1 : q 0 = 1) (hq : q^7 = 1)
    (hl : l = 3 ∨ l = 5) (ha : p ∈ H) (hd : q ∈ H) (hne : q ≠ p) : False := by
  have hr := (normalizer_alternative hp hc h1 hq hl).resolve_left hne
  let g : H := ⟨p^4*q,H.mul_mem (H.pow_mem ha _) hd⟩
  have hm := orderOf_dvd_natCard g
  rw [← orderOf_injective H.subtype Subtype.val_injective,hb] at hm
  change orderOf (p^4*q) ∣ 336 at hm
  rw [hr] at hm
  exact (by decide : ¬5 ∣ 336) hm

end Septic.Price
