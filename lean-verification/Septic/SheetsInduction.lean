import Septic.SevenCharacters

/-! Записка 38, §§3–5 и 9. Вычисление индуцированных знаков
по фиксированным подмножествам, с различением равных по длине циклов. -/
namespace Septic.SevenCharacters

def types : List (List Nat) :=
  [[1,1,1,1,1,1,1], [2,2,1,1,1], [3,1,1,1,1], [3,3,1],
   [4,2,1], [5,1,1], [3,2,2], [7], [7]]

def parity (s : List Nat) : Int := (-1 : Int) ^ (s.sum - s.length)
def period (s : List Nat) : Nat := s.foldl Nat.lcm 1

/-- На каждом шаге очередной цикл либо лежит в отмеченном
подмножестве целиком, либо целиком лежит в дополнении. -/
def choices : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | a :: s => (choices s).flatMap fun (u,v) => [(a::u,v),(u,a::v)]

def fixed (k : Nat) (s : List Nat) := (choices s).filter fun z => z.1.sum == k

def induced (k : Nat) : Row :=
  dbl (types.map fun t => ((fixed k t).map fun z => parity z.1).sum)

theorem cycle_data :
    types.length = 9 ∧
    (types.all fun t => t.sum == 7 && parity t == 1 && t.all (· > 0)) = true ∧
    types.map period = [1,2,3,3,4,5,6,7,7] ∧
    (sizes.count 70, sizes.count 280) = (1,1) ∧
    table[4]![2]! ≠ table[5]![2]! ∧
    (table.drop 1 |>.all fun r => r[6]!.1 != 0) = true ∧
    (ten.map Prod.fst) = ((ten.map conj).map Prod.fst) := by
  decide +kernel

/-- Вещественные части в указанных столбцах ненулевые для каждого типа.
Десятки не меняют вещественную часть при перестановке классов. -/
theorem supports :
    ([1,2,3,6].all fun i => table[i]![7]!.1 != 0 &&
      table[i]![7]!.1 == table[i]![8]!.1) = true ∧
    ([4,5].all fun i => table[i]![3]!.1 != 0 && table[i]![5]!.1 != 0) = true ∧
    table[7]![4]!.1 ≠ 0 ∧ table[7]![5]!.1 ≠ 0 ∧
    table[8]![3]!.1 ≠ 0 ∧ table[8]![4]!.1 ≠ 0 := by
  decide +kernel

theorem subset_counts :
    (types.map fun t => (fixed 2 t).length) = [21,5,6,0,1,1,2,0,0] ∧
    (types.map fun t => (fixed 3 t).length) = [35,7,5,2,1,0,1,0,0] ∧
    21 * 120 = 2520 ∧ 35 * 72 = 2520 := by
  decide +kernel

/-- Проекция из стабилизатора тройки на четыре оставшиеся буквы. -/
theorem triples_projection :
    (fixed 3 [3,2,2]) = [([3],[2,2])] ∧
    ((fixed 3 [3,3,1]).map fun z => period z.2) = [3,3] ∧
    (fixed 3 [4,2,1]) = [([2,1],[4])] ∧
    (period [2,2], period [4]) = (2,4) := by
  decide +kernel

theorem sign_induced :
    induced 2 = decompose [0,1,0,0,0,0,1,0,0] ∧
    induced 3 = decompose [0,0,1,1,0,0,1,0,0] ∧
    induced 2 ≠ table[7]! ∧ induced 3 ≠ table[8]! := by
  decide +kernel

theorem pairs_character :
    dbl (types.map fun s => Int.ofNat (s.count 1)) = decompose [1,1,0,0,0,0,0,0,0] ∧
    (types.map fun s => (s.count 1)) = [7,3,4,1,1,2,0,0,0] := by
  decide +kernel

end Septic.SevenCharacters
