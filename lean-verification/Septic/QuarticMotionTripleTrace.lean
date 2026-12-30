import Septic.QuarticMotionCycleClasses
import Septic.NinetyHodgeDimension

/-! Записка 62. §6. След по двадцати тройкам в целочисленных координатах. -/
namespace Septic.QuarticMotion
open Finset Equiv Module Ninety.Hodge
open scoped Classical TensorProduct
variable {k : Type} [Field k]

def axisDiff (i a : Label) : ℤ :=
  (if a = i then 1 else 0) - (if a = 6 then 1 else 0)

def thirdMinor (i : Fin 20) (a b c : Label) : ℤ :=
  let v := basisTriples i
  axisDiff v.1 a * axisDiff v.2.1 b * axisDiff v.2.2 c -
  axisDiff v.1 a * axisDiff v.2.1 c * axisDiff v.2.2 b -
  axisDiff v.1 b * axisDiff v.2.1 a * axisDiff v.2.2 c +
  axisDiff v.1 b * axisDiff v.2.1 c * axisDiff v.2.2 a +
  axisDiff v.1 c * axisDiff v.2.1 a * axisDiff v.2.2 b -
  axisDiff v.1 c * axisDiff v.2.1 b * axisDiff v.2.2 a

def thirdEntry (p : Perm Label) (i j : Fin 20) : ℤ :=
  let v := basisTriples j
  thirdMinor i (p v.1) (p v.2.1) (p v.2.2)

def thirdTrace (p : Perm Label) : ℤ := ∑ i, thirdEntry p i i

set_option maxHeartbeats 2600000 in
theorem third_identity : ∀ i j, thirdEntry 1 i j = if j = i then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 2600000 in
theorem third_table : ∀ i, thirdTrace (classPerm i) = thirdValue (classRow i) := by
  decide +kernel

end Septic.QuarticMotion
