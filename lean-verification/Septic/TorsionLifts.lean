import Septic.TorsionAction
import Mathlib.Tactic.IntervalCases

/-! Записка 49, §7. Каждый элемент A₇ допускает подъём,
фиксирующий точки порядка, делящего 2ⁿ, для любого фиксированного n.
Используются простота, некоммутативность и не более четырёх
точек порядка, делящего два. -/
namespace Septic.Deformation.Action
variable {G A : Type*} [Group G] [AddCommGroup A] (a : Action G A)
    (π : G →* A7) (hπ : Function.Surjective π)
    (h₂ : Finite {P : A // P+P = 0}) (hc : Nat.card {P : A // P+P = 0} ≤ 4)

include hπ h₂ hc

theorem first_level : (a.level 1).map π = ⊤ := by
  letI := simple_A7
  rcases ((a.normal 1).map π hπ).eq_bot_or_eq_top with h|h
  · have hh := (a.level 1).map_eq_bot_iff.mp h
    choose j hj using hπ
    let T := {P : A // P+P = 0}
    let φ (g : A7) (P : T) : T := ⟨a.act (j g) P,by rw [← map_add,P.property,map_zero]⟩
    have hi : Function.Injective φ := by
      intro g k he
      have hk : (j g)⁻¹ * j k ∈ a.level 1 := by
        intro P hp
        rw [pow_one,two_smul] at hp
        have hP : a.act (j g) P = a.act (j k) P := congrArg Subtype.val
          (congrFun he (⟨P,hp⟩ : T))
        rw [a.mul,← hP,a.inv']
      have hz := MonoidHom.mem_ker.mp (hh hk)
      rwa [map_mul,map_inv,hj,hj,inv_mul_eq_one] at hz
    have hcard := Nat.card_le_card_of_injective φ hi
    rw [order_A7,Nat.card_fun] at hcard
    have hu : Nat.card T ≤ 4 := hc
    interval_cases Nat.card T <;> norm_num at hcard
  · exact h

theorem all_levels (n : ℕ) : (a.level (n+1)).map π = ⊤ := by
  letI := simple_A7
  induction n with
  | zero => exact a.first_level π hπ h₂ hc
  | succ n ih =>
    rcases ((a.normal (n+1+1)).map π hπ).eq_bot_or_eq_top with h|h
    · obtain ⟨x,hx⟩ := exists_ne (1 : A7)
      have hm : x ∈ Subgroup.center A7 := by
        apply Subgroup.mem_center_iff.mpr
        intro y
        obtain ⟨g,hg,hg'⟩ : y ∈ (a.level (n+1)).map π := ih.symm ▸ Subgroup.mem_top _
        obtain ⟨t,ht,ht'⟩ : x ∈ (a.level (n+1)).map π := ih.symm ▸ Subgroup.mem_top _
        have hh := MonoidHom.mem_ker.mp ((a.level (n+1+1)).map_eq_bot_iff.mp h
          (a.commutator (by omega) hg ht))
        rwa [map_mul,map_mul,map_mul,map_inv,map_inv,hg',ht',mul_inv_eq_one,
          mul_inv_eq_iff_eq_mul] at hh
      rw [alternatingGroup.center_eq_bot (by simp [Label]),Subgroup.mem_bot] at hm
      exact (hx hm).elim
    · exact h

end Septic.Deformation.Action
