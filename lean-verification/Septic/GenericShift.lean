import Septic.ShiftSeparation
import Septic.TwistedSquares

/-! Записка 43, лемма 3. Все непустые произведения после сдвига
остаются неквадратами даже с фиксированным ненулевым множителем. -/
namespace Septic
open IntermediateField Filter
open scoped IntermediateField

variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    {t : Label → M} {D : IntermediateField k M}
    (hfg : (⊤ : IntermediateField k M).FG) (ht : ∀ i, t i ∈ D)
    (r : Realizes k t) (hi : Function.Injective t)

def IndependentSquares {ι : Type} (x : ι → M) : Prop :=
  ∀ s : Finset ι, s.Nonempty → ¬IsSquare (∏ i ∈ s, x i)

include hfg ht r hi in
theorem generic_shift {p m : M} (hp : Transcendental D p) (hm : m ≠ 0) :
    ∀ᶠ a : k in cofinite, ∀ s : Finset Label, s.Nonempty →
      ¬IsSquare (m * ∏ i ∈ s, (t i - (p + algebraMap k M a))) := by
  apply eventually_all.mpr
  intro s
  by_cases hs : s.Nonempty
  · have hh := finite_twisted_squares (fg_over D⟮p⟯ (fg_over D hfg))
      (a := fun a => shiftProduct p (translated D ht a) s)
      (fun a => shiftProduct_ne hp _ _) (by
        intro a b hab
        apply shiftProduct_separate hp (translated_injective D ht hi a) _ hs
        intro i j he
        exact shift_separation r hi hab i j (congrArg D.val he)) hm
    filter_upwards [hh] with a ha _
    rw [translated_eval] at ha
    exact ha
  · exact Eventually.of_forall fun _ h => (hs h).elim

include hfg ht r hi in
theorem generic_independent {p : M} (hp : Transcendental D p) :
    ∀ᶠ a : k in cofinite, IndependentSquares (fun i => t i - (p + algebraMap k M a)) := by
  filter_upwards [generic_shift hfg ht r hi hp one_ne_zero] with a ha
  simpa only [IndependentSquares,one_mul] using ha

end Septic
