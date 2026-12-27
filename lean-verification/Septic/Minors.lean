import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Записка 11, §3. Все 7 + 21 + 35 подмножеств столбцов [C | I₄].
Коэффициенты в ℤ, так что миноры дают единицы и при составном модуле. -/
namespace Septic.Minors

def entry (i : Fin 4) (j : Fin 7) : ℤ :=
  if j.val < 3 then (if i.val + j.val = 3 then 0 else 1)
  else if j.val = 3 + i.val then 1 else 0

def unitSign (x : ℤ) := x = 1 ∨ x = -1
instance (x : ℤ) : Decidable (unitSign x) := inferInstanceAs (Decidable (x = 1 ∨ x = -1))

theorem singles : ∀ i, ∃ a, unitSign (entry a i) := by decide

theorem pairs : ∀ i j, i < j → ∃ a b, a < b ∧
    unitSign (entry a i * entry b j - entry a j * entry b i) := by decide

def minor (i j k : Fin 7) (a b c : Fin 4) : ℤ :=
  entry a i * entry b j * entry c k - entry a i * entry b k * entry c j -
  entry a j * entry b i * entry c k + entry a j * entry b k * entry c i +
  entry a k * entry b i * entry c j - entry a k * entry b j * entry c i

set_option maxHeartbeats 1500000 in
theorem triples : ∀ i j k, i < j → j < k →
    (unitSign (minor i j k 0 1 2) ∨ unitSign (minor i j k 0 1 3) ∨
     unitSign (minor i j k 0 2 3) ∨ unitSign (minor i j k 1 2 3)) := by decide

theorem minor_eq_det (i j k : Fin 7) (a b c : Fin 4) :
    minor i j k a b c =
    Matrix.det !![entry a i, entry a j, entry a k;
                  entry b i, entry b j, entry b k;
                  entry c i, entry c j, entry c k] := by
  rw [Matrix.det_fin_three]
  rfl

end Septic.Minors
