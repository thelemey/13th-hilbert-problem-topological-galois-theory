import Septic.CurveIndexOrbitWeight

/-! Записка 04. §6. Нижняя оценка суммы по группе через отмеченные точки транзитивного множества. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {G Y : Type} [Group G] [Fintype G] [MulAction G Y] [Fintype Y]
    {p q r : ℕ}

theorem average_lower (x : Y) (hx : ∀ y, ∃ g : G, g • x = y)
    (u : Fin p → Y) (hu : Function.Injective u)
    (n : G → ℕ) (hn : ∀ i g, g • x = u i → r ≤ n g) :
    Nat.card G * (p*r) ≤ Nat.card Y * ∑ g, n g := by
  let O := orbit G x
  letI : Fintype (stabilizer G x) := Fintype.ofFinite _
  let e : G ≃ O × stabilizer G x := (orbitProdStabilizerEquivGroup G x).symm
  have he (g : G) : (e g).1.val = g • x := rfl
  let h (y : Y) := if y ∈ Set.range u then r else 0
  have hh (g : G) : h (e g).1.val ≤ n g := by
    rw [he]
    unfold h
    split
    · rename_i h'
      obtain ⟨i,hi⟩ := h'
      exact hn i g hi.symm
    exact Nat.zero_le _
  have hh' := sum_le_sum (s:=univ) (fun g _ => hh g)
  change (∑ g, (fun a : O × stabilizer G x => h a.1.val) (e g)) ≤ _ at hh'
  rw [Equiv.sum_comp e (fun a : O × stabilizer G x => h a.1.val),Fintype.sum_prod_type] at hh'
  let j : Fin p ↪ O := ⟨fun i => ⟨u i,hx (u i)⟩,fun _ _ hi => hu (congrArg Subtype.val hi)⟩
  have hl := (sum_le_sum_of_subset_of_nonneg
    (f:=fun a : O => ∑ _ : stabilizer G x, h a.val) (subset_univ (univ.map j))
    (fun _ _ _ => Nat.zero_le _)).trans hh'
  have hj (i : Fin p) : h (j i).val = r := if_pos ⟨i,rfl⟩
  rw [sum_map] at hl
  simp only [hj,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hl
  have hc : Nat.card G = Nat.card Y * Fintype.card (stabilizer G x) := by
    have hu : Nat.card O = Nat.card Y :=
      Nat.card_congr (Equiv.ofBijective (fun a : O => a.val)
        ⟨Subtype.val_injective,fun y => ⟨⟨y,hx y⟩,rfl⟩⟩)
    rw [Nat.card_congr e,Nat.card_prod,hu,Nat.card_eq_fintype_card (α:=stabilizer G x)]
  rw [hc,mul_assoc,mul_left_comm (Fintype.card (stabilizer G x))]
  exact Nat.mul_le_mul_left _ hl

end Septic.CurveIndex
