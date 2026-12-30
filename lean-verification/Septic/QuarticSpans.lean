import Septic.QuarticTop

/-! Записка 63, §2. Старшие формы в степенях от двух до шести.
Одинаковый набор из 24 мономов во всех трёх специализациях. -/
namespace Septic.QuarticSpans
open QuarticTraces (Input Mon homogeneous)
open QuarticCheck53 (Poly)
open QuarticTop (basis index top combine)

/-- Индексы в списке однородных мономов данной степени, начиная с нуля. -/
def free : Nat → List Nat
  | 0 => [0]
  | 1 => [0,1,2]
  | 2 => [0,1,3,4,5]
  | 3 => [0,4,5,7,8,9]
  | 4 => [9,10,12,13,14]
  | 5 => [18,19,20]
  | 6 => [27]
  | _ => []

def selected (n : Nat) : List Mon := (free n).map fun i => (homogeneous n)[i]!

def products (D : Input) (n : Nat) : List Poly :=
  ([2,3,4].filter (· ≤ n)).flatMap fun d =>
    (homogeneous (n-d)).map fun e => List.replicate (index e) 0 ++ top D d

def verify (D : Input) (p n : Nat) (ws : List (List Nat)) : Bool :=
  let A := products D n ++ (selected n).map basis
  ws.length == (homogeneous n).length &&
    ((homogeneous n).zipWith (fun e w =>
      w.length == A.length && QuarticCheck29.congr p (combine A w) (basis e)) ws).all id

theorem standard_monomials :
    ((List.range 8).map fun n => (selected n).length) = [1,3,5,6,5,3,1,0] ∧
    ((List.range 8).flatMap selected).eraseDups.length = 24 ∧
    ((List.range 8).all fun n => (free n).all fun i => i < (homogeneous n).length) = true ∧
    (120 - 24 : Nat) = 96 := by decide +kernel

theorem low_shifts :
    ((List.range 7).all fun n =>
      ((homogeneous n).map index).eraseDups.length == (homogeneous n).length &&
      ([2,3,4].filter (· ≤ n)).all fun d =>
        (homogeneous (n-d)).all fun a =>
          (homogeneous d).all fun b =>
            let c := (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)
            (homogeneous n).contains c && index c == index a + index b) = true := by
  decide +kernel

end Septic.QuarticSpans
