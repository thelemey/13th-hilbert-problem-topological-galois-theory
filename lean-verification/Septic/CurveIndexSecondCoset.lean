import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.OrderOfElement

/-! Записка 04. §4. Вторая неподвижная точка в действии на смежных классах. -/
namespace Septic.CurveIndex
open MulAction
open scoped Classical
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {s : G}

theorem second_coset {p : ℕ} [Fact p.Prime] (hs : orderOf s = p)
    (hi : 1 < H.index % p) :
    ∃ g : G, g ∉ H ∧ g⁻¹ * s * g ∈ H := by
  let C := Subgroup.zpowers s
  have hc : Nat.card C = p^1 := by rw [pow_one,← hs];exact Nat.card_zpowers _
  have he := (IsPGroup.of_card hc).card_modEq_card_fixedPoints (G ⧸ H)
  rw [← H.index_eq_card] at he
  let X := fixedPoints C (G ⧸ H)
  change H.index % p = Nat.card X % p at he
  rw [he] at hi
  have ht : 1 < Nat.card X := lt_of_lt_of_le hi (Nat.mod_le _ _)
  by_contra! h
  have hz (x : X) : x.val = ((1 : G) : G ⧸ H) := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    have hh : (g : G ⧸ H) = ((s * g : G) : G ⧸ H) :=
      (hx (⟨s,Subgroup.mem_zpowers s⟩ : C)).symm
    have hm : g⁻¹ * s * g ∈ H := by
      rw [mul_assoc]
      exact QuotientGroup.eq.mp hh
    have hg : g ∈ H := Classical.byContradiction fun hn => h g hn hm
    exact (QuotientGroup.eq.mpr (by rw [inv_one,one_mul]; exact hg)).symm
  haveI : Subsingleton X := ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
  letI : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at ht
  exact ht.not_ge (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)

theorem second_five (hs : orderOf s = 5) (hG : Nat.card G = 2520)
    (hH : Nat.card H = 360) : ∃ g : G, g ∉ H ∧ g⁻¹ * s * g ∈ H := by
  have hi := H.index_mul_card
  rw [hG,hH] at hi
  have ht : H.index = 7 := by omega
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact second_coset hs (by rw [ht]; decide)

end Septic.CurveIndex
