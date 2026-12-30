/-! Записка 02, лемма 3. Численные противоречия
для трёх значений геометрического рода и действие нормализаторов. -/
namespace Septic.SurfaceBounds

theorem canonical_map {p k : Nat} (hp : 3 ≤ p) (hb : k ≤ 9*(p+1))
    (hd : 2520*(p-2) ≤ k) : False := by omega

/-- p = p_g, k = K², d = K·F, s = max(F²,0).
Допускается отрицательный квадрат исходного дивизора. -/
theorem pencil {p k a d s g : Nat} (hp : 2 ≤ p) (hk : k > 0) (hb : k ≤ 9*(p+1))
    (ha : p-1 ≤ a) (hm : a*d ≤ k) (hi : k*s ≤ d*d)
    (hg : 2*g ≤ d+s+2) :
    d ≤ 27 ∧ s ≤ 27 ∧ g ≤ 28 ∧ 84*(g-1) < 2520 := by
  have hd : d ≤ k := by
    have := Nat.mul_le_mul_right d (show 1 ≤ a by omega)
    rw [Nat.one_mul] at this
    omega
  have hd' : d ≤ 27 := by
    by_cases h : d ≤ 27
    · exact h
    · have he := Nat.mul_le_mul_left a (show 28 ≤ d by omega)
      omega
  have hs : s ≤ d := by
    have he := Nat.mul_le_mul_right d hd
    by_cases h : s ≤ d
    · exact h
    · have := Nat.mul_lt_mul_of_pos_left (show d < s by omega) hk
      omega
  omega

/-- n — длина орбиты, b — порядок стабилизатора,
g — род нормализации, d — пересечение с каноническим классом. -/
theorem canonical_curve {n b k d g : Nat} (h : n*b = 2520)
    (hdeg : n*d ≤ k) (hk : k ≤ 18) (hk' : 0 < k)
    (had : 2*(g-1)*k ≤ d*k+d*d) (hur : b ≤ 84*(g-1)) : False := by
  have hn : n > 0 := by
    cases n with
    | zero => simp at h
    | succ n => omega
  have hd : d ≤ k := by
    have := Nat.mul_le_mul_right d hn
    rw [Nat.one_mul] at this
    omega
  have he := Nat.mul_le_mul_left d hd
  have hg : g-1 ≤ d := by
    by_cases ht : g-1 ≤ d
    · exact ht
    · have hh := Nat.mul_lt_mul_of_pos_right (show 2*d < 2*(g-1) by omega) hk'
      rw [Nat.mul_assoc 2 d k] at hh
      omega
  have hh := Nat.mul_le_mul_left n (show b ≤ 84*d by omega)
  rw [h,← Nat.mul_assoc,Nat.mul_comm n 84,Nat.mul_assoc] at hh
  omega

/-- На двух весах не помещается орбита умножения на 2
ни по модулю 7, ни по модулю 5. -/
theorem weights (p : Nat) (hp : p = 7 ∨ p = 5) {i j : Nat}
    (hi : i < p) (hj : j < p) (hn : i ≠ 0)
    (h₁ : 2*i % p = i ∨ 2*i % p = j)
    (h₂ : 2*j % p = i ∨ 2*j % p = j) : False := by
  rcases hp with rfl|rfl <;> omega

theorem standard {b : Nat} (hl : 7 ≤ b) (hu : b ≤ 10)
    (h₇ : 3 ∣ b-5) (h₅ : 2 ∣ b-3) : False := by omega

/-- При тривиальном действии на H² две формулы Лефшеца дают
отрицательный квадрат. t обозначает ν − K·R. -/
theorem trivial {b t r : Int} (hl : 1 ≤ b) (hu : b ≤ 10)
    (h₇ : 3 ∣ b+2) (h₅ : 2 ∣ b+2) (hh : t = 4) (ht : b+2 = t-r) :
    (b = 4 ∨ b = 10) ∧ r < 0 := by omega

end Septic.SurfaceBounds
