import Septic.Jacobian

/-! Записки 40–42. Аддитивные группы допускают кручение.
В формулах сдвига строки матрицы — координаты дифференциалов. -/
namespace Septic.Invariants

theorem additive_vanishing {k V A : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup A] (I : V →+ A) (v : V) {c : k} (hc : c^3 = 2)
    (hinv : I ((c^3) • v) = I v) : I v = 0 := by
  rw [hc, two_smul, map_add] at hinv
  exact add_left_cancel (hinv.trans (add_zero _).symm)

theorem sylow_indices : Nat.gcd (Nat.gcd (Nat.gcd 315 280) 504) 360 = 1 := by decide

/-- Two consecutive degrees suffice. The coefficient groups upstairs
may be different. The existence of such extensions is a separate issue. -/
theorem transfer {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (d : ℕ) (x : A) (r : A →+ B) (s : A →+ C) (t : B →+ A) (u : C →+ A)
    (ht : t (r x) = d • x) (hu : u (s x) = (d+1) • x)
    (hr : r x = 0) (hs : s x = 0) : x = 0 := by
  rw [hr, map_zero] at ht
  rw [hs, map_zero, add_smul, one_smul, ← ht, zero_add] at hu
  exact hu.symm

variable {F : Type*} [Field F]

def det3 (x y z : Fin 3 → F) : F :=
  Matrix.det !![x 0, x 1, x 2; y 0, y 1, y 2; z 0, z 1, z 2]

theorem shift (x y z h : Fin 3 → F) :
    det3 (x+h) (y+h) (z+h) = det3 x y z + det3 h (y-x) (z-x) := by
  simp [det3, Matrix.det_fin_three]
  ring

theorem center (x y z m : Fin 3 → F) :
    det3 (x-m) (y-m) (z-m) =
      det3 x y z - det3 m y z - det3 x m z - det3 x y m := by
  simp [det3, Matrix.det_fin_three]
  ring

def ratio (a b c x : F) : F := (x-a)*(b-c)/((x-c)*(b-a))

theorem square_ratio (a b c x : F) :
    ratio (a^2) (b^2) (c^2) (x^2) =
      ratio a b c x * ((x+a)*(b+c)/((x+c)*(b+a))) := by
  unfold ratio
  rw [div_mul_div_comm]
  congr 1 <;> ring

/-- The determinant in the cubic example in note 42, §7. -/
theorem cubic_example (b c : F) :
    Matrix.det !![(1 : F), 0, 0; 0, 1, b/(3*c); 0, 0, 2/(3*c)] = 2/(3*c) := by
  simp [Matrix.det_fin_three]

end Septic.Invariants
