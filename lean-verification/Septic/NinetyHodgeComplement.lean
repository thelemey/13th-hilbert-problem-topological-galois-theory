import Septic.NinetyHodgeTable

/-! Записка 52. §4. Координаты звезды через ориентированное дополнение и стягивание с вектором единиц. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

abbrev Four := Label × Label × Label × Label

def remaining : Fin 35 → Four :=
  ![(3,4,5,6),(2,4,5,6),(2,3,5,6),(2,3,4,6),(2,3,4,5),(1,4,5,6),(1,3,5,6),(1,3,4,6),(1,3,4,5),(1,2,5,6),(1,2,4,6),(1,2,4,5),(1,2,3,6),(1,2,3,5),(1,2,3,4),(0,4,5,6),(0,3,5,6),(0,3,4,6),(0,3,4,5),(0,2,5,6),(0,2,4,6),(0,2,4,5),(0,2,3,6),(0,2,3,5),(0,2,3,4),(0,1,5,6),(0,1,4,6),(0,1,4,5),(0,1,3,6),(0,1,3,5),(0,1,3,4),(0,1,2,6),(0,1,2,5),(0,1,2,4),(0,1,2,3)]

def rest (a b c : Label) := remaining ⟨((code a b c).natAbs-1)%35,by omega⟩

def orient (a b c : Label) : ℤ := (-1 : ℤ)^(a.val+b.val+c.val-3)

def Complete (a b c : Label) (v : Four) : Prop :=
  v.1 < v.2.1 ∧ v.2.1 < v.2.2.1 ∧ v.2.2.1 < v.2.2.2 ∧
  ∀ x : Label, x = a ∨ x = b ∨ x = c ∨ x = v.1 ∨ x = v.2.1 ∨ x = v.2.2.1 ∨ x = v.2.2.2

instance (a b c : Label) (v : Four) : Decidable (Complete a b c v) := by
  unfold Complete
  infer_instance

theorem rest_correct : ∀ a b c, a < b → b < c → Complete a b c (rest a b c) := by
  decide +kernel

def signedSum (i : Row) (v : Four) : Pair :=
  raw i v.1 v.2.1 v.2.2.1 - raw i v.1 v.2.1 v.2.2.2 +
  raw i v.1 v.2.2.1 v.2.2.2 - raw i v.2.1 v.2.2.1 v.2.2.2

set_option maxHeartbeats 4500000 in
theorem star_check : ∀ i a b c, a < b → b < c →
    times (orient a b c,0) (signedSum i (rest a b c)) = times (0,1) (raw i a b c) := by
  decide +kernel

set_option maxHeartbeats 4500000 in
theorem contraction_check : ∀ (i : Row) (a b : Label),
    raw i a b 0 + raw i a b 1 + raw i a b 2 + raw i a b 3 + raw i a b 4 + raw i a b 5 + raw i a b 6 = (0,0) := by
  decide +kernel

end Hodge

end Septic.Ninety
