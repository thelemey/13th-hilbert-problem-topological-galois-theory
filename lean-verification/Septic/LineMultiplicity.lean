import Septic.PlaceValue
import Septic.RamificationDegree

/-! Записка 51. Кратности слоёв над проективной прямой, включая бесконечность. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}

noncomputable def mult (x : M) (a : Option F) (v : Valuation M ℤᵐ⁰) : ℕ :=
  match a with
  | none => poleOrder v x
  | some z => fiberMult v x (algebraMap F M z)

theorem at_infinity : 0 < mult x (none : Option F) v ↔ 1 < v x := by
  change 0 < poleOrder v x ↔ _
  constructor
  · intro hn
    by_contra! hh
    have hu := order_nonneg _ hh
    unfold poleOrder at hn
    omega
  intro hn
  have hh := order_of_pole _ hn
  unfold poleOrder
  omega

theorem at_finite (hx : Transcendental F x) (z : F) :
    0 < mult x (some z) w.val ↔ Pic.Value w x z := by
  have hn : algebraMap F M z - x ≠ 0 :=
    sub_ne_zero.mpr (fun he => hx (he ▸ isAlgebraic_algebraMap z))
  rw [Pic.value_iff,w.val.map_sub_swap,← order_pos w.val hn]
  simp only [mult,fiberMult]
  omega

theorem mult_unique (hv : CurvePlace F v) (hx : Transcendental F x)
    (ha : 0 < mult x a v) (hb : 0 < mult x b v) : a = b := by
  let w : Pic.Place F M := ⟨v,hv⟩
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some z =>
      have hh := (at_finite (w:=w) hx z).mp hb
      exact ((at_infinity.mp ha).not_ge (Reduces.val_le hh)).elim
  | some z =>
    have hh := (at_finite (w:=w) hx z).mp ha
    cases b with
    | none => exact ((at_infinity.mp hb).not_ge (Reduces.val_le hh)).elim
    | some t =>
      have ht := (at_finite (w:=w) hx t).mp hb
      exact congrArg some ((Pic.constResidue w).injective (Reduces.unique hh ht))

theorem mult_exists [IsAlgClosed F] (h : CurveField F M) (hv : CurvePlace F v)
    (hx : Transcendental F x) : ∃ a : Option F, 0 < mult x a v := by
  rcases le_or_gt (v x) 1 with hz|hz
  · let w : Pic.Place F M := ⟨v,hv⟩
    obtain ⟨z,he⟩ := Pic.value_exists (w:=w) h hz
    exact ⟨some z,(at_finite (w:=w) hx z).mpr he⟩
  exact ⟨none,at_infinity.mpr hz⟩

theorem mult_term [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hv : CurvePlace F v)
    (hd : d ≠ 0) (ha : 0 < mult x a v) :
    ramificationTerm d x v = (mult x a v : ℤ)-1 := by
  cases a with
  | none => exact h.pole_term hv hd (order_of_pole v (at_infinity.mp ha))
  | some a => exact h.finite_term hv hd (a:=a) ha

end Septic.Parameters
