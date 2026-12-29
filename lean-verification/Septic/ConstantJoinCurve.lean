import Septic.PairGenus
import Septic.FreeParameter

/-! Записка 50. После расширения констант достаточно, чтобы двигался один элемент поля кривой. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable {F : IntermediateField k M} {u : M}

theorem moving_join (hc : algebraicClosure F M = ⊥)
    (hd : Algebra.trdeg k D = 1) (hu : u ∈ D) (ht : Transcendental F u) :
    ∀ a ∈ D, Transcendental k a → Transcendental F a := by
  intro a ha hn he
  have hm := mem_algebraicClosure_iff.mpr he
  rw [hc] at hm
  obtain ⟨b,hb⟩ := mem_bot.mp hm
  have h : a ∈ F := hb ▸ b.property
  have hi : AlgebraicIndependent k ![u,a] :=
    free_cons (algebraicIndependent_iff_transcendental.mpr hn)
      (by intro i; fin_cases i; exact h) ht
  have he' : AlgebraicIndependent k ![(⟨u,hu⟩ : D),⟨a,ha⟩] := by
    apply AlgebraicIndependent.of_comp D.val
    convert hi using 1
    funext i;fin_cases i <;> rfl
  have hh := he'.cardinalMk_le_trdeg
  simp [hd] at hh

theorem join_curve_of_rational {t : M}
    (hD : D.FG) (ht : Transcendental F t) (hd : D ≤ F⟮t⟯.restrictScalars k)
    (hu : u ∈ D) (hx : Transcendental F u) :
    CurveField F (adjoin F (D : Set M)) := by
  let L := adjoin F (D : Set M)
  have he : L ≤ F⟮t⟯ := adjoin_le_iff.mpr hd
  refine ⟨top_fg (ConstantCurve.join_fg F hD),le_antisymm
    ((trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans
      (trdeg_singleton ht).le) (Cardinal.one_le_iff_ne_zero.mpr ?_)⟩
  intro hz
  letI : Algebra.IsAlgebraic F L := trdeg_eq_zero_iff.mp hz
  exact hx ((Algebra.IsAlgebraic.isAlgebraic (⟨u,subset_adjoin F _ hu⟩ : L)).algHom L.val)

end Septic.Descent
