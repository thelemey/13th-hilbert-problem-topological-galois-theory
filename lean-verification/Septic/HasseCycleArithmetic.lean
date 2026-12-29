import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Записка 55. §5. Многочлены в сертификатах орбит Фробениуса. Коэффициенты идут от младшего к старшему. -/
namespace Septic.HasseWitt


namespace Cycles

abbrev Coeffs := List ℕ

def ev {R : Type} [CommRing R] (x : R) : Coeffs → R
  | [] => 0
  | a::p => (a:R) + x * ev x p

def blend : Coeffs → Coeffs → Coeffs
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::blend p q

def stretch (a : ℕ) (p : Coeffs) := p.map (a * ·)

def times : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, q => blend (stretch a q) (0::times p q)

def compose : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, q => blend [a] (times q (compose p q))

def divisible : Coeffs → Bool
  | [] => true
  | a::p => decide (a % 17 = 0) && divisible p

def same (p q : Coeffs) := divisible (blend p (stretch 16 q))

variable {R : Type} [CommRing R] (x : R)

theorem ev_blend (p q : Coeffs) : ev x (blend p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [blend,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [blend,ev]
    | cons b q =>
      rw [blend,ev,ih,ev,ev,Nat.cast_add]
      ring

theorem ev_stretch (a : ℕ) (p : Coeffs) : ev x (stretch a p) = (a:R) * ev x p := by
  induction p with
  | nil => simp [stretch,ev]
  | cons b p ih =>
    change ev x ((a*b)::stretch a p) = _
    rw [ev,ih,ev,Nat.cast_mul]
    ring

theorem ev_times (p q : Coeffs) : ev x (times p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [times,ev]
  | cons a p ih =>
    rw [times,ev_blend,ev_stretch,ev,ih,ev,Nat.cast_zero]
    ring

theorem ev_compose (p q : Coeffs) : ev x (compose p q) = ev (ev x q) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [compose,ev_blend,ev_times,ih]
    simp [ev]

theorem ev_map {S : Type} [CommRing S] (φ : R →+* S) (p : Coeffs) :
    φ (ev x p) = ev (φ x) p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => rw [ev,map_add,map_natCast,map_mul,ih,ev]

variable [CharP R 17] {p q : Coeffs}

theorem ev_divisible (h : divisible p = true) : ev x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [divisible,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [ev,CharP.natCast_eq_natCast_mod R 17 a,h.1,Nat.cast_zero,ih h.2,mul_zero,add_zero]

theorem ev_same (h : same p q = true) : ev x p = ev x q := by
  have hh := ev_divisible x (p:=blend p (stretch 16 q)) h
  rw [ev_blend,ev_stretch,Nat.cast_ofNat] at hh
  have hz : (17:R) = 0 := by
    change ((17:ℕ):R) = 0
    rw [CharP.cast_eq_zero_iff R 17]
  linear_combination hh - ev x q * hz

def identityX : Coeffs := [0,1]

def powerX : Coeffs := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]

omit [CharP R 17] in
theorem ev_identityX : ev x identityX = x := by simp [identityX,ev]

omit [CharP R 17] in
theorem ev_powerX : ev x powerX = x^17 := by
  simp [powerX,ev]
  ring

omit [CharP R 17] in
theorem ev_one : ev x [1] = 1 := by simp [ev]

end Cycles

end Septic.HasseWitt
