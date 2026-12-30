import Septic.QuarticMotionSheets
import Mathlib.GroupTheory.OrderOfElement

/-! Записка 62. §9. Единый показатель, убивающий все перестановки листов. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    {p : Y → B} {f : C(A, B)}

noncomputable def sheetPeriod (p : Y → B) (f : C(A, B)) :=
  Nat.card (Equiv.Perm (Sheets p f))

theorem sheet_period_pos (p : Y → B) (f : C(A, B)) [Finite (Sheets p f)] :
    0 < sheetPeriod p f := Nat.card_pos

theorem sheet_period [Finite (Sheets p f)] (g : Sheets p f) {τ : A → A}
    (hc : Continuous τ) (hs : Surjective τ) (ht : ∀ a, f (τ a) = f a) (a : A) :
    g.val (τ^[sheetPeriod p f] a) = g.val a := by
  let T (u : Sheets p f) : Sheets p f :=
    ⟨⟨u.val ∘ τ,u.val.continuous.comp hc⟩,funext fun z =>
      (congrFun u.property (τ z)).trans (ht z)⟩
  have hi : Injective T := by
    intro u v he
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    obtain ⟨b,rfl⟩ := hs z
    exact congrArg (fun w : Sheets p f => w.val b) he
  let e : Equiv.Perm (Sheets p f) := Equiv.ofBijective T ⟨hi,Finite.surjective_of_injective hi⟩
  have he (n : ℕ) (b : A) : ((e^n) g).val b = g.val (τ^[n] b) := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,Function.iterate_succ_apply]
      exact ih (τ b)
  rw [← he,show e ^ sheetPeriod p f = 1 from pow_card_eq_one']
  rfl

end Septic.QuarticMotion
