import Septic.CurveAfterDrop
import Septic.SepticShifts

/-! Записка 41, теорема 1 для любого заранее заданного
непостоянного элемента ориентированного поля септики. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

theorem septic_fixed_shift (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (u : Triple)
    {h : orientedBase k a b c x} (hh : h ∉ (⊥ : IntermediateField k (orientedBase k a b c x))) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    let y := labelIn K x
    (¬SolvableByTower K L ↔ PreservesShift L y u h) ∧
    (PreservesShift L y u h ↔ PreservesCenteredShift L y u h) := by
  intro K L y
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  have he : Transcendental k h := by
    intro halg
    have hm := mem_algebraicClosure_iff.mpr halg
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K)] at hm
    exact hh hm
  have hc := curve_after_drop ρ y hρ (oriented_fg k a b c x) (oriented_trdeg hi ht x) he
  exact fixed_shift_of_curve ρ y hρ hj (oriented_basis hi ht x) u hc

end Septic
