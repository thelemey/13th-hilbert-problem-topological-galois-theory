import Septic.CurveIndexCycleForms
import Septic.CurveIndexParity
import Septic.ThresholdFanoMarks
import Septic.ThresholdTypes

/-! Записка 04. §6. Две неподвижные буквы пятёрки и шесть неподвижных плоскостей двойной тройки. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {Y : Type} [MulAction (Perm Label) Y] [Fintype Y]
    {p q r : ℕ} {t : A7} {b : Perm Label}

open Threshold Threshold.Fano

theorem fixed_labels (ht : orderOf t = 5) :
    ∃ a : Fin 2 → Label, Function.Injective a ∧ ∀ i, t • a i = a i := by
  let S := t.val.supportᶜ
  have hc : Fintype.card S = 2 := by
    have hu := shape t
    unfold Shape at hu
    rw [Fintype.card_coe,show S = t.val.supportᶜ from rfl,card_compl,Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => by
      change t.val (e i).val = (e i).val
      exact notMem_support.mp (mem_compl.mp (e i).property)⟩

theorem plane_transitive (x y : Planes) : ∃ g : Perm Label, g • x = y := by
  obtain ⟨a,ha⟩ := x.property
  obtain ⟨b,hb⟩ := y.property
  refine ⟨b*a⁻¹,Subtype.ext ?_⟩
  change (b*a⁻¹) • x.val = y.val
  rw [← ha,mul_smul,inv_smul_smul]
  exact hb

theorem plane_lower (x : Planes) (ht : t.val.cycleType = {3,3})
    (n : A7 → ℕ) (hn : ∀ g : A7, t.val • (g.val • x) = g.val • x → 2 ≤ n g) :
    1008 ≤ ∑ g, n g := by
  obtain ⟨u,hu,hf⟩ := move_fixed (type_three.trans ht.symm) fixed_three
  obtain ⟨a,ha,hc⟩ := odd_double ht
  have hh := (parity_lower x (plane_transitive x) u hu hf ha hc n hn).trans
    (Nat.mul_le_mul_right _ Fano.size)
  omega

end Septic.CurveIndex
