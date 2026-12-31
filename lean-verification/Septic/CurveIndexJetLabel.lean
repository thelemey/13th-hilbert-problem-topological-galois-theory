import Septic.Triples
import Mathlib.Logic.Equiv.Option

/-! Записка 04. §7, лемма 4. Аффинная карта семи упорядоченных корней является свободной при различных корнях. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {E : Type} [Field E] {z : Label → E}

def labelAction : A7 →* Equiv.Perm (Option Label) where
  toFun g := g.val.optionCongr
  map_one' := by ext i;cases i <;> rfl
  map_mul' _ _ := by ext i;cases i <;> rfl

def jetLabels (z : Label → E) : Option Label → E
  | none => 1
  | some i => z i

theorem label_action_free (hz : Function.Injective z) (g : A7) (hg : g ≠ 1) :
    jetLabels z ≠ jetLabels z ∘ labelAction g := by
  intro h
  apply hg
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact hz (congrFun h (some i)).symm

theorem label_action_perm (g : A7) :
    ∃ e : Equiv.Perm Label, labelAction g ∘ some = some ∘ e := ⟨g.val,rfl⟩

end Septic.CurveIndex
