/-! Записка 63, §3. Натуральные числа d задают длины орбит
Фробениуса. Проверка делителей и восстановление правого столбца. -/
namespace Septic.QuarticCycleSizes

theorem divisor23 {d : Nat} (hd : d ∣ 23) (h1 : ¬d ∣ 1) : d = 23 := by
  have hb := Nat.le_of_dvd (by decide : 0 < 23) hd
  have h : ∀ i : Fin 24, i.val ∣ 23 → ¬i.val ∣ 1 → i.val = 23 := by decide +kernel
  exact h ⟨d,Nat.lt_succ_of_le hb⟩ hd h1

theorem divisor24 {d : Nat} (hd : d ∣ 24) (h8 : ¬d ∣ 8) (h12 : ¬d ∣ 12) : d = 24 := by
  have hb := Nat.le_of_dvd (by decide : 0 < 24) hd
  have h : ∀ i : Fin 25, i.val ∣ 24 → ¬i.val ∣ 8 → ¬i.val ∣ 12 → i.val = 24 := by
    decide +kernel
  exact h ⟨d,Nat.lt_succ_of_le hb⟩ hd h8 h12

/-- Длины орбит заданы произвольным списком, в том числе с повторами. -/
theorem one_orbit {n : Nat} (hn : 0 < n) (ds : List Nat)
    (hs : ds.sum = n) (he : ∀ d ∈ ds, d = n) : ds = [n] := by
  cases ds with
  | nil => simp at hs; omega
  | cons a t =>
    have ha := he a (by simp)
    subst a
    cases t with
    | nil => rfl
    | cons b t =>
      have hb := he b (by simp)
      simp only [List.sum_cons] at hs
      omega

theorem orbit23 (ds : List Nat) (hs : ds.sum = 23)
    (hf : ∀ d ∈ ds, d ∣ 23 ∧ ¬d ∣ 1) : ds = [23] :=
  one_orbit (by decide) ds hs fun d h => divisor23 (hf d h).1 (hf d h).2

theorem orbit24 (ds : List Nat) (hs : ds.sum = 24)
    (hf : ∀ d ∈ ds, d ∣ 24 ∧ ¬d ∣ 8 ∧ ¬d ∣ 12) : ds = [24] :=
  one_orbit (by decide) ds hs fun d h => divisor24 (hf d h).1 (hf d h).2.1 (hf d h).2.2

def fixed (j : Nat) (ds : List Nat) : Nat :=
  ((ds.filter fun d => j % d == 0)).sum

theorem counts (j : Nat) :
    fixed j [1,23] = 1 + (if 23 ∣ j then 23 else 0) ∧
    fixed j [24] = (if 24 ∣ j then 24 else 0) := by
  by_cases a : j % 23 = 0 <;> by_cases b : j % 24 = 0 <;>
    simp [fixed,Nat.mod_one,List.sum_cons,Nat.dvd_iff_mod_eq_zero,a,b]

end Septic.QuarticCycleSizes
