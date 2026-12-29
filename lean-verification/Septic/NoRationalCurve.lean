import Septic.ConstantJoinCurve
import Septic.RationalGenusZero

/-! Записка 50. Подполе положительного рода в поле F(t) содержится в алгебраически замкнутом F. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable [IsAlgClosed k] [CharZero k] [CharZero M]
    {F : IntermediateField k M} [IsAlgClosed F] {p : M}

theorem positive_constant (hp : Transcendental F p) (hc : algebraicClosure F M = ⊥)
    (hd : Algebra.trdeg k D = 1) (hf : D.FG) (hg : 0 < gapGenus k D)
    (hle : D ≤ F⟮p⟯.restrictScalars k) : D ≤ F := by
  intro u hu
  by_contra hn
  have ht : Transcendental F u := by
    intro ha
    have hh := mem_algebraicClosure_iff.mpr ha
    rw [hc] at hh
    obtain ⟨b,hb⟩ := mem_bot.mp hh
    exact hn (hb ▸ b.property)
  have he := moving_join hc hd hu ht
  have hl := join_curve_of_rational hf hp hle hu ht
  have hn' := genus_adjoin F ⟨top_fg hf,hd⟩ he hl
  have hj : adjoin F (D : Set M) ≤ F⟮p⟯ := adjoin_le_iff.mpr hle
  exact (ne_of_gt hg) (hn'.symm.trans (no_rational_cover hp hl (inclusion hj)))

end Septic.Descent
