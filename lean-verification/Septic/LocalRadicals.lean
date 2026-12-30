/-! Записка 11, §§2–3. Классы параметров в аддитивной записи.
После четырёх присоединений каждый класс восстанавливается
суммой двух строк минус одна строка. Индекс 4 — нулевая строка. -/
namespace Septic.LocalRadicals
open Lean.Grind

def bit (i : Fin 7) (a : Fin 5) : Bool :=
  match i.val with
  | 0 => a.val == 0 || a.val == 1 || a.val == 2
  | 1 => a.val == 0 || a.val == 1 || a.val == 3
  | 2 => a.val == 0 || a.val == 2 || a.val == 3
  | n => a.val + 3 == n

def sum (i : Fin 7) (a b : Fin 5) := (bit i a).toNat + (bit i b).toNat

set_option maxHeartbeats 1500000 in
theorem selector : ∀ i j k : Fin 7, i ≠ j → i ≠ k →
    ∃ a b c : Fin 5,
      sum i a b = (bit i c).toNat + 1 ∧
      sum j a b = (bit j c).toNat ∧ sum k a b = (bit k c).toNat := by
  decide +kernel

variable {K : Type} [IntModule K]

def piece (x : K) (b : Bool) := if b then x else 0

theorem one (x : K) (a b c : Bool) (h : a.toNat+b.toNat = c.toNat+1) :
    piece x a + piece x b - piece x c = x := by
  cases a <;> cases b <;> cases c <;> simp [piece] at * <;> grind

theorem zero (x : K) (a b c : Bool) (h : a.toNat+b.toNat = c.toNat) :
    piece x a + piece x b - piece x c = 0 := by
  cases a <;> cases b <;> cases c <;> simp [piece] at * <;> grind

def row (i j k : Fin 7) (x y z : K) (a : Fin 5) :=
  piece x (bit i a) + piece y (bit j a) + piece z (bit k a)

theorem recover (i j k : Fin 7) (h : i ≠ j) (g : i ≠ k) :
    ∃ a b c : Fin 5, ∀ x y z : K,
      row i j k x y z a + row i j k x y z b - row i j k x y z c = x := by
  obtain ⟨a,b,c,hx,hy,hz⟩ := selector i j k h g
  refine ⟨a,b,c,fun x y z => ?_⟩
  have he := one x (bit i a) (bit i b) (bit i c) hx
  have hf := zero y (bit j a) (bit j b) (bit j c) hy
  have hg := zero z (bit k a) (bit k b) (bit k c) hz
  unfold row
  grind

theorem kill (i j k : Fin 7) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (x y z : K) (h : ∀ a : Fin 4, row i j k x y z a.castSucc = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have he (a : Fin 5) : row i j k x y z a = 0 := by
    by_cases ha : a.val < 4
    · exact h ⟨a.val,ha⟩
    have hu : ∀ r : Fin 7, bit r a = false := by
      have hh : a = 4 := Fin.ext (by omega)
      rw [hh]
      decide
    simp only [row,hu,piece]
    grind
  have hf (a : Fin 5) : row j i k y x z a = 0 := by
    rw [row,AddCommMonoid.add_comm (piece y _)]
    exact he a
  have hg (a : Fin 5) : row k i j z x y a = 0 := by
    have hh := he a
    unfold row at hh ⊢
    grind
  obtain ⟨a,b,c,hx⟩ := recover (K := K) i j k hi hj
  obtain ⟨d,e,f,hy⟩ := recover (K := K) j i k hi.symm hk
  obtain ⟨p,q,r,hz⟩ := recover (K := K) k i j hj.symm hk.symm
  have h1 := hx x y z
  have h2 := hy y x z
  have h3 := hz z x y
  rw [he,he,he] at h1
  rw [hf,hf,hf] at h2
  rw [hg,hg,hg] at h3
  grind

theorem single (x y z : K) (h : x+y+z = 0) : z = -x-y := by grind

end Septic.LocalRadicals
