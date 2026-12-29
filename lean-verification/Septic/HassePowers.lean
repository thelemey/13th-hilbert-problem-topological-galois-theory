import Septic.HassePacking
import Mathlib.Tactic.Ring

/-! Записка 55. §5. Рекурсия для остатков степеней. Натуральные коэффициенты удобны для проверки подстановкой Кронекера. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {R S : Type} [CommSemiring R] [CommSemiring S]

structure Seven (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R

namespace Seven

def get (q : Seven R) : ℕ → R
  | 0 => q.a
  | 1 => q.b
  | 2 => q.c
  | 3 => q.d
  | 4 => q.e
  | 5 => q.f
  | _ => q.g

def map (j : R →+* S) (q : Seven R) : Seven S :=
  ⟨j q.a,j q.b,j q.c,j q.d,j q.e,j q.f,j q.g⟩

def step (t : R) (q : Seven R) : Seven R :=
  ⟨16*q.g,q.a+16*q.g*t^6,q.b+16*q.g*t,q.c+16*q.g*t,q.d,q.e,q.f⟩

def eval (q : Seven R) (x : R) :=
  q.a + q.b*x + q.c*x^2 + q.d*x^3 + q.e*x^4 + q.f*x^5 + q.g*x^6

theorem get_map (j : R →+* S) (q : Seven R) (i : ℕ) :
    (map j q).get i = j (q.get i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | n+6 => rfl

theorem step_map (j : R →+* S) (t : R) (q : Seven R) :
    map j (step t q) = step (j t) (map j q) := by
  simp only [map,step,map_add,map_mul,map_ofNat,map_pow]

end Seven

def powers (t : R) : ℕ → Seven R
  | 0 => ⟨1,0,0,0,0,0,0⟩
  | n+1 => (powers t n).step t

theorem map_powers (j : R →+* S) (t : R) (n : ℕ) :
    Seven.map j (powers t n) = powers (j t) n := by
  induction n with
  | zero => simp [powers,Seven.map]
  | succ n ih => rw [powers,Seven.step_map,ih,powers]

def entry (t : R) (j i : ℕ) := (powers t (17*i)).get j

theorem map_entry (h : R →+* S) (t : R) (j i : ℕ) :
    h (entry t j i) = entry (h t) j i := by
  rw [entry,← Seven.get_map,map_powers,entry]

theorem eval_entry (B j i : ℕ) :
    (entry (X:ℕ[X]) j i).eval B = entry B j i := by
  simpa only [coe_evalRingHom,eval_X] using map_entry (evalRingHom B) X j i

end Septic.HasseWitt
