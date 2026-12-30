import Septic.CurveIndexHurwitzNormal

/-! Записка 04. §5. Два явных списка Фано с нумерацией от нуля. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}
open Threshold.Fano

def fanoRelabel (d : Label) : Perm Label := if d = 1 then swap 4 5 else swap 5 6
def diagram (d : Label) : Table := fanoRelabel d • base

def firstSeven : List (Label × Label × Label) :=
  [(0,1,2),(0,3,5),(0,4,6),(1,3,4),(1,5,6),(2,3,6),(2,4,5)]

def secondSeven : List (Label × Label × Label) :=
  [(0,1,2),(0,3,4),(0,5,6),(1,3,6),(1,4,5),(2,3,5),(2,4,6)]

set_option maxHeartbeats 1500000 in
theorem diagram_lists : ∀ i j l : Label, i < j → j < l →
    ((diagram 1).val i j = l ↔ (i,j,l) ∈ firstSeven) ∧
    ((diagram 2).val i j = l ↔ (i,j,l) ∈ secondSeven) := by
  decide +kernel

theorem diagram_stable {d : Label} (hd : d = 1 ∨ d = 2) :
    bridge d • diagram d = diagram d ∧ doubleThree • diagram d = diagram d := by
  rcases hd with rfl|rfl <;> constructor <;> apply Table.ext <;>
    apply funext <;> intro i <;> apply funext <;> intro j <;> revert j i <;> decide +kernel

theorem preserves_base {d : Label} (hd : d = 1 ∨ d = 2) :
    (fanoRelabel d)⁻¹ * bridge d * fanoRelabel d ∈ H ∧
    (fanoRelabel d)⁻¹ * doubleThree * fanoRelabel d ∈ H := by
  obtain ⟨ha,hb⟩ := diagram_stable hd
  unfold diagram at ha hb
  constructor
  · rw [mem_stabilizer_iff,mul_smul,mul_smul,ha,inv_smul_smul]
  rw [mem_stabilizer_iff,mul_smul,mul_smul,hb,inv_smul_smul]

end Septic.CurveIndex
