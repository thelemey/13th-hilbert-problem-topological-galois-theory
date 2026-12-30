import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Записка 58. §§3–4. Точное вычисление с матрицами над квадратичным полем. -/
namespace Septic.Price
namespace Plane

abbrev Pair := ℤ × ℤ
abbrev Raw := Fin 3 → Fin 3 → Pair

def prod (δ a b : Pair) : Pair :=
  (a.1*b.1 + δ.1*a.2*b.2, a.1*b.2 + a.2*b.1 + δ.2*a.2*b.2)

def Entry (δ : Pair) (A B D : Raw) (i j : Fin 3) : Prop :=
  D i j + D i j =
    prod δ (A i 0) (B 0 j) + prod δ (A i 1) (B 1 j) + prod δ (A i 2) (B 2 j)

instance (δ : Pair) (A B D : Raw) (i j : Fin 3) : Decidable (Entry δ A B D i j) := by
  unfold Entry
  infer_instance

variable {k : Type} [Field k] {δ : Pair} {t : k}
def read (t : k) (v : Pair) := (v.1:k) + v.2*t

def Root (δ : Pair) (t : k) : Prop := t^2 = (δ.1:k) + δ.2*t

theorem read_add (t : k) (a b : Pair) : read t (a+b) = read t a + read t b := by
  simp only [read,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem read_mul (ht : Root δ t) (a b : Pair) :
    read t (prod δ a b) = read t a * read t b := by
  unfold Root at ht
  simp only [read,prod,Int.cast_add,Int.cast_mul]
  linear_combination -(a.2:k)*b.2 * ht

noncomputable def mat (t : k) (A : Raw) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j => read t (A i j)/2

noncomputable def lin (t : k) (A : Raw) : Module.End k (Fin 3 → k) :=
  (mat t A).toLin'

theorem lin_mul [CharZero k] (ht : Root δ t) {A B D : Raw}
    (h : ∀ i j, Entry δ A B D i j) : lin t D = lin t A * lin t B := by
  have he : mat t D = mat t A * mat t B := by
    ext i j
    have hh := congrArg (read t) (show D i j + D i j =
        prod δ (A i 0) (B 0 j) + prod δ (A i 1) (B 1 j) + prod δ (A i 2) (B 2 j) from h i j)
    simp only [read_add,read_mul ht] at hh
    simp only [Matrix.mul_apply,mat,Matrix.of_apply,Fin.sum_univ_three]
    linear_combination hh/4
  rw [lin,he,Matrix.toLin'_mul]
  rfl

def identityRaw : Raw := fun i j => if i = j then (2,0) else (0,0)

theorem lin_identity [CharZero k] (t : k) : lin t identityRaw = 1 := by
  have he : mat t identityRaw = 1 := by
    ext i j
    by_cases h : i = j <;> simp [mat,identityRaw,read,h,Matrix.one_apply]
  rw [lin,he,Matrix.toLin'_one]
  rfl

end Plane

end Septic.Price
