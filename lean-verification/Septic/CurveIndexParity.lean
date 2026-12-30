import Septic.CurveIndexAverage
import Septic.ThresholdFanoSize

/-! Записка 04. §6. Двойной подсчёт для класса с нечётным элементом централизатора. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {Y : Type} [MulAction (Perm Label) Y] [Fintype Y]
    {p q r : ℕ} {t : A7} {b : Perm Label}

theorem parity_sum (hb : sign b = -1) (f : Perm Label → ℕ) :
    (∑ g, f g) = (∑ g : A7, f g.val) + ∑ g : A7, f (b*g.val) := by
  let j : A7 ⊕ A7 → Perm Label := Sum.elim Subtype.val (fun g => b * g.val)
  have he (g : A7) : sign (b*g.val) = -1 := by
    rw [map_mul,hb,mem_alternatingGroup.mp g.property,mul_one]
  have hn : ∀ a g : A7, a.val ≠ b*g.val := by
    intro a g h
    have hh := congrArg sign h
    rw [mem_alternatingGroup.mp a.property,he] at hh
    exact (by decide : (1:ℤˣ) ≠ -1) hh
  have hi : Function.Injective j := by
    rintro (a|a) (g|g) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hn a g h).elim
    · exact (hn g a h.symm).elim
    exact congrArg Sum.inr (Subtype.ext (mul_left_cancel h))
  have hc : Fintype.card (A7 ⊕ A7) = Fintype.card (Perm Label) := by
    rw [Fintype.card_sum,← Nat.card_eq_fintype_card,order_A7,← Nat.card_eq_fintype_card,
      Threshold.Fano.perm_card]
  let e := Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr ⟨hi,hc⟩)
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type]
  rfl

theorem parity_lower (x : Y) (hx : ∀ y, ∃ g : Perm Label, g • x = y)
    (u : Fin p → Y) (hu : Function.Injective u)
    (hf : ∀ i, t.val • u i = u i)
    (hb : sign b = -1) (hc : Commute t.val b)
    (n : A7 → ℕ) (hn : ∀ g : A7, t.val • (g.val • x) = g.val • x → r ≤ n g) :
    2520 * (p*r) ≤ Nat.card Y * ∑ g, n g := by
  let f (g : Perm Label) := if t.val • (g • x) = g • x then r else 0
  have hh (i : Fin p) (g : Perm Label) (hh : g • x = u i) : r ≤ f g :=
    le_of_eq (if_pos (by rw [hh,hf])).symm
  have hl := average_lower x hx u hu f hh
  rw [Threshold.Fano.perm_card,parity_sum hb] at hl
  have he (g : A7) : f (b * g.val) = f g.val := by
    unfold f
    rw [mul_smul,← mul_smul t.val b,hc.eq,mul_smul]
    simp only [(MulAction.injective b).eq_iff]
  have hm : (∑ g : A7, f g.val) ≤ ∑ g, n g := by
    apply sum_le_sum
    intro g _
    unfold f
    split
    · exact hn _ (by assumption)
    exact Nat.zero_le _
  simp_rw [he] at hl
  rw [mul_add] at hl
  have := Nat.mul_le_mul_left (Nat.card Y) hm
  omega

end Septic.CurveIndex
