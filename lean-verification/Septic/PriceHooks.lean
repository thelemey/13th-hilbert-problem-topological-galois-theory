import Septic.PriceShapes

/-! Записка 58. §§7–9. Числовые значения формулы крюков с делением пополам для самосопряжённых диаграмм. -/
namespace Septic.Price
variable {n cap fuel : ℕ} {p : List ℕ}

def column (p : List ℕ) (j : ℕ) := (p.filter fun a => j < a).length

def transpose (p : List ℕ) := (List.range (p.headD 0)).map (column p)

def hooks (p : List ℕ) := p.zipIdx.flatMap fun x =>
  (List.range x.1).map fun j => x.1 - j + column p j - x.2 - 1

def hookDim (alt : Bool) (p : List ℕ) :=
  let d := p.sum.factorial / (hooks p).prod
  if alt && transpose p == p then d/2 else d

def hookTest (n : ℕ) (a : Bool) (d : ℕ) : Bool :=
  ((shapes n n n).all fun p => decide
    (0 < hookDim a p ∧ (hooks p).prod ∣ n.factorial ∧
     (hookDim a p = 1 ∨ d ≤ hookDim a p))) &&
  ((shapes n n n).any fun p => decide (hookDim a p = d))

def sevenTest (a : Bool) (d : ℕ) : Bool :=
  ((shapes 7 7 7).all fun p => decide
    ((hookDim a p = 6 ↔ p = [6,1] ∨ p = [2,1,1,1,1,1]) ∧
     (hookDim a p ≤ 6 ∨ d ≤ hookDim a p))) &&
  ((shapes 7 7 7).any fun p => decide (hookDim a p = d))

set_option maxHeartbeats 800000 in
theorem hook_values :
    hookTest 5 false 4 = true ∧ hookTest 6 true 5 = true ∧ hookTest 6 false 5 = true ∧
    hookTest 7 true 6 = true ∧ hookTest 7 false 6 = true ∧
    sevenTest true 10 = true ∧ sevenTest false 14 = true := by decide +kernel

theorem hook_gap {a : Bool} {d : ℕ} (ht : hookTest n a d = true) (μ : n.Partition) :
    hookDim a (μ.parts.sort (· ≥ ·)) = 1 ∨ d ≤ hookDim a (μ.parts.sort (· ≥ ·)) := by
  simp only [hookTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  exact (ht.1 _ (partition_shape μ)).2.2

end Septic.Price
