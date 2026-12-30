import Septic.SevenCharacters

/-! Записка 19, §§6–7. Перебор ветвлений в verify_rank.py.
Групповая таблица берётся из записки 03. Проверка не требует
реализуемости каждого профиля алгебраическим накрытием. -/
namespace Septic.OrbitProfiles
open SevenCharacters

def orders : List Nat := [1,2,3,3,4,5,6,7,7]
def powers : List (List Nat) := [[0],[0,1],[0,2,2],[0,3,3],[0,4,1,4],[0,5,5,5,5],
  [0,6,2,1,2,6],[0,7,7,7,8,8,8],[0,8,8,8,7,7,7]]
def fix : List (List Nat) :=
  [[1,1,1,1,1,1,1,1,1],[6,4,4,2,2,2,2,0,0],[10,4,4,4,2,2,2,1,1],
   [10,4,4,4,2,2,2,1,1],[14,8,6,4,4,2,4,2,2],[14,8,4,6,4,2,2,2,2],
   [15,7,7,5,3,3,3,3,3],[21,11,5,7,5,5,3,3,3],[35,17,11,11,9,7,5,5,5]]

theorem cyclic :
    (powers.map List.length) = orders ∧
    (indices.all fun i => fix[i]![7]! == fix[i]![8]! &&
      indices.all fun j =>
        let v := (powers[j]!.map fun k => table[i]![k]!).foldl add (0,0)
        v == (Int.ofNat (2*orders[j]!*fix[i]![j]!),0)) = true := by decide +kernel

/-- Неубывающие списки классов от a до 7 включительно. -/
def choices : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, a => (List.range' a (8-a)).flatMap fun i => (choices n i).map (i :: ·)

def genus (q : Nat) (cs : List Nat) : Int :=
  1 + 1260 * (2*(q : Int)-2+cs.length) -
    Int.ofNat (cs.map fun i => 1260/orders[i]!).sum

def counts (q : Nat) (cs : List Nat) : List Int :=
  indices.map fun j =>
    (if j = 0 then 2 else 0) + (2*(q : Int)-2+cs.length) * dims[j]! -
      Int.ofNat (cs.map fun i => fix[j]![i]!).sum

def allowed (q : Nat) (cs : List Nat) : Bool :=
  let g := genus q cs
  let m := counts q cs
  2 ≤ g && g-(q : Int) < 773 &&
    indices.all fun j => 0 ≤ m[j]! && (j == 2 || j == 3 || m[j]! % 2 == 0)

def indexOfCurve (cs : List Nat) : Nat :=
  2520 / (cs.map fun i => orders[i]!).foldl Nat.lcm 1

def extra (d : Nat) := ((List.range 13).filter fun n => 2^n < d).length

def support (m : List Int) : Nat :=
  (indices.map fun j => if j = 0 ∨ j = 3 ∨ m[j]! = 0 then 0 else dims[j]!).sum

def lower (q : Nat) (cs : List Nat) : Nat :=
  (genus q cs).toNat - q + extra (indexOfCurve cs) * support (counts q cs)

def valid (q n : Nat) := (choices n 1).filter (allowed q)

def inspect (q n : Nat) : Bool :=
  (valid q n).all fun cs =>
    let m := counts q cs
    let d := indexOfCurve cs
    let a := extra d
    m[0]! == 2*(q : Int) && m[2]! == m[3]! &&
    (indices.map fun j => m[j]! * Int.ofNat dims[j]!).sum == 2*genus q cs &&
    2^a ≥ d && (a == 0 || 2^(a-1) < d) &&
    (q == 0 && cs == [1,4,7] || lower q cs ≥ 811)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem profiles :
    ([3,4,5].map fun n => (choices n 1).length) = [84,210,462] ∧
    (choices 1 1).length = 7 ∧
    ([3,4,5].map fun n => (valid 0 n).length) = [42,16,0] ∧
    (valid 1 1).length = 1 ∧ 42+16+0+1 = 59 ∧
    inspect 0 3 = true ∧ inspect 0 4 = true ∧ inspect 0 5 = true ∧ inspect 1 1 = true ∧
    ((valid 0 3).any fun cs => lower 0 cs == 811) = true := by
  decide +kernel

theorem exception :
    let cs := [1,4,7]
    allowed 0 cs = true ∧ genus 0 cs = 136 ∧ indexOfCurve cs = 90 ∧
    counts 0 cs = [0,0,3,3,0,0,2,2,4] ∧ support (counts 0 cs) = 81 ∧
    extra 90 = 7 ∧ lower 0 cs = 703 := by decide +kernel

theorem refinement (a b : Nat) (hs : a+b = 3) (hd : a = b+1 ∨ b = a+1) :
    ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ 136+7*(81+10) = 773 ∧ 2*773 = 1546 := by
  omega

end Septic.OrbitProfiles
