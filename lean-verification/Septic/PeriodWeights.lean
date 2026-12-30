/-! Записка 32, §§2–3. Порядок в точке ветвления и численные
размерности для противоположных характеров. Суммы дробных частей
считаются с общим знаменателем m, включая несвязные накрытия. -/

namespace Septic.PeriodWeights

theorem local_order (g e k n : Nat) (he : 0 < e) :
    let m := g*e
    let r := k*(g*n) % m
    let v := e-1 - k*n%e
    r = g*(k*n%e) ∧ v < e ∧ v+k*n%e+1 = e ∧
      e*(k*n/e) + (e-1) = k*n + v := by
  dsimp only
  have h := Nat.mod_lt (k*n) he
  have hu := Nat.mod_add_div (k*n) e
  rw [Nat.mul_left_comm k g n,Nat.mul_mod_mul_left]
  omega

def mass (m k : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => k*n % m + mass m k ns

def visible (m k : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => (if k*n % m = 0 then 0 else 1) + visible m k ns

def dim (m k : Nat) (ns : List Nat) := mass m k ns / m - 1

variable {m k l : Nat}

theorem point (hm : 0 < m) (hk : k+l = m) (n : Nat) :
    (k*n%m = 0 ↔ l*n%m = 0) ∧
    k*n%m + l*n%m = m*(if k*n%m = 0 then 0 else 1) := by
  have h := Nat.mod_add_mod_eq (a := k*n) (b := l*n) (c := m)
  rw [← Nat.add_mul,hk,Nat.mul_mod_right] at h
  have h1 := Nat.mod_lt (k*n) hm
  have h2 := Nat.mod_lt (l*n) hm
  split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> split at h <;> omega

theorem integral (k : Nat) {ns : List Nat} (hs : m ∣ ns.sum) :
    m * (mass m k ns / m) = mass m k ns := by
  have eq (xs : List Nat) : mass m k xs % m = k * xs.sum % m := by
    induction xs with
    | nil => simp [mass]
    | cons x xs ih =>
      rw [mass,List.sum_cons,Nat.mul_add,Nat.mod_add_mod, Nat.add_mod,ih,
        ← Nat.add_mod]
  apply Nat.mul_div_cancel_left'
  apply Nat.dvd_of_mod_eq_zero
  rw [eq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hs k)

theorem sum (hm : 0 < m) (hk : k+l = m) (ns : List Nat) :
    visible m k ns = visible m l ns ∧
    mass m k ns + mass m l ns = m * visible m k ns ∧
    (visible m k ns = 0 ↔ mass m k ns = 0) ∧
    (visible m k ns = 0 ↔ mass m l ns = 0) := by
  induction ns with
  | nil => simp [visible,mass]
  | cons n xs ih =>
    obtain ⟨he,hp⟩ := point hm hk n
    simp only [visible,mass,Nat.mul_add]
    by_cases hz : k*n%m = 0
    · rw [if_pos hz,if_pos (he.mp hz),Nat.mul_zero]
      omega
    · rw [if_neg hz,if_neg (fun h => hz (he.mpr h)),Nat.mul_one]
      rw [if_neg hz,Nat.mul_one] at hp
      omega

theorem dim_zero {a b n : Nat} (hs : a + b = n) (hz : n = 0) :
    a - 1 = 0 ∧ b - 1 = 0 := by omega

theorem dim_pos {a b n : Nat} (hs : a + b = n) (ha : a ≠ 0) (hb : b ≠ 0) :
    a - 1 + (b - 1) + 2 = n := by omega

theorem dimensions (hm : 0 < m) (hk : k+l = m) {ns : List Nat} (hs : m ∣ ns.sum) :
    visible m k ns = visible m l ns ∧
    (visible m k ns = 0 → dim m k ns = 0 ∧ dim m l ns = 0) ∧
    (0 < visible m k ns → dim m k ns + dim m l ns + 2 = visible m k ns) := by
  obtain ⟨he,h,ha,hb⟩ := sum hm hk ns
  have hx := integral k hs
  have hy := integral l hs
  have hc : mass m k ns / m + mass m l ns / m = visible m k ns :=
    Nat.mul_left_cancel hm (by rw [Nat.mul_add,hx,hy,h])
  unfold dim
  refine ⟨he,dim_zero hc,fun hv => ?_⟩
  have hp : mass m k ns / m ≠ 0 := by
    intro hz
    rw [hz,Nat.mul_zero] at hx
    omega
  have hq : mass m l ns / m ≠ 0 := by
    intro hz
    rw [hz,Nat.mul_zero] at hy
    omega
  exact dim_pos hc hp hq

end Septic.PeriodWeights
