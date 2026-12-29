import Septic.HasseCycleArithmetic

/-! Записка 55. §5. Проверка точного периода каждого корня по тождествам Безу. -/
namespace Septic.HasseWitt


namespace Cycles

structure Link where
  inverse : Coeffs
  correction : Coeffs
  target : Coeffs
  quotient : Coeffs

structure Orbit where
  lower : Coeffs
  imageX : Coeffs
  quotient : Coeffs
  links : List Link

def Orbit.poly (o : Orbit) : Coeffs := o.lower ++ [1]

def Orbit.size (o : Orbit) := o.links.length + 1

/-- Первое тождество даёт обратный к currentPoly − X в факторкольце.
Второе вычисляет следующий образ под действием Фробениуса. -/
def chain (p imageX currentPoly : Coeffs) : List Link → Bool
  | [] => same currentPoly identityX
  | l::ls =>
    same (times currentPoly l.inverse)
      (blend (blend [1] (times identityX l.inverse)) (times p l.correction)) &&
    (same (compose currentPoly imageX) (blend l.target (times p l.quotient)) &&
      chain p imageX l.target ls)

def Orbit.valid (o : Orbit) :=
  decide (o.poly.length = o.size + 1) &&
  (same powerX (blend o.imageX (times o.poly o.quotient)) &&
    chain o.poly o.imageX o.imageX o.links)

variable {k : Type} [Field k] [CharP k 17] {x : k}

def Returns (x y : k) (n : ℕ) : Prop :=
  y^(17^n) = x ∧ ∀ i : ℕ, i < n → y^(17^i) ≠ x

omit [CharP k 17] in
theorem returns_step {y : k} {n : ℕ} (hne : y ≠ x) (h : Returns x (y^17) n) :
    Returns x y (n+1) := by
  refine ⟨?_,?_⟩
  · rw [pow_succ',pow_mul]
    exact h.1
  intro i hi
  cases i with
  | zero => simpa only [pow_zero,pow_one] using hne
  | succ i =>
    rw [pow_succ',pow_mul]
    exact h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem power_ev (p : Coeffs) : (ev x p)^17 = ev (x^17) p := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ev_map x (frobenius k 17) p

theorem chain_sound {p imageX currentPoly : Coeffs} {ls : List Link} (hp : ev x p = 0)
    (hf : x^17 = ev x imageX) (h : chain p imageX currentPoly ls = true) :
    Returns x (ev x currentPoly) ls.length := by
  induction ls generalizing currentPoly with
  | nil =>
    rw [chain] at h
    have he := ev_same x h
    rw [ev_identityX] at he
    simp [Returns,he]
  | cons l ls ih =>
    rw [chain,Bool.and_eq_true,Bool.and_eq_true] at h
    have hn := ev_same x h.1
    rw [ev_times,ev_blend,ev_blend,ev_one,ev_times,ev_identityX,ev_times,hp,
      zero_mul,add_zero] at hn
    have he := ev_same x h.2.1
    rw [ev_compose,← hf,← power_ev,ev_blend,ev_times,hp,zero_mul,add_zero] at he
    rw [List.length_cons]
    apply returns_step
    · intro heq
      rw [heq] at hn
      exact (one_ne_zero : (1:k) ≠ 0) (by linear_combination -hn)
    rw [he]
    exact ih h.2.2

def ExactPeriod (x : k) (d : ℕ) : Prop :=
  x^(17^d) = x ∧ ∀ i : ℕ, 0 < i → i < d → x^(17^i) ≠ x

theorem Orbit.period {o : Orbit} (ho : o.valid = true) (hp : ev x o.poly = 0) :
    ExactPeriod x o.size := by
  rw [Orbit.valid,Bool.and_eq_true,Bool.and_eq_true] at ho
  have hf := ev_same x ho.2.1
  rw [ev_powerX,ev_blend,ev_times,hp,zero_mul,add_zero] at hf
  have h := chain_sound hp hf ho.2.2
  rw [← hf] at h
  refine ⟨?_,?_⟩
  · rw [Orbit.size,pow_succ',pow_mul]
    exact h.1
  intro i hi hd
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ i =>
    rw [pow_succ',pow_mul]
    exact h.2 i (Nat.lt_of_succ_lt_succ hd)

theorem Orbit.length {o : Orbit} (ho : o.valid = true) :
    o.poly.length = o.size + 1 := by
  rw [Orbit.valid,Bool.and_eq_true,decide_eq_true_eq] at ho
  exact ho.1

end Cycles

end Septic.HasseWitt
