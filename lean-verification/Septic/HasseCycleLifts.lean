import Septic.HasseCycleAssembly

/-! Записка 55. §5. Оба продолжения Фробениуса на метки двойного корня и реализация всех строк таблицы. -/
namespace Septic.HasseWitt
open Polynomial Finset Equiv
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

namespace Cycles

omit [CharP k 17] in
theorem Realizes.double {p : k[X]} {ds : List ℕ} (h : Realizes p ds)
    (a : k) (ha : a^17 = a) (swapped : Bool) :
    Realizes ((X-C a)^2 * p) (if swapped then 2::ds else 1::1::ds) := by
  cases swapped
  · have one : X - C a = ∏ _ : Fin (0+1), (X - C a) := by simp
    have hh := h.prepend (fun _ : Fin (0+1) => a) one (fun _ => ha.symm)
    rw [sq,mul_assoc]
    exact hh.prepend (fun _ : Fin (0+1) => a) one (fun _ => ha.symm)
  exact h.prepend (fun _ : Fin (1+1) => a) (by simp) (fun _ => ha.symm)

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem Realizes.repeated {p : k[X]} {ds : List ℕ} (h : Realizes p ds)
    (a : ℕ) (swapped : Bool) :
    Realizes ((ev (X:k[X]) [a,1])^2 * p) (if swapped then 2::ds else 1::1::ds) := by
  have he : (-(a:k))^17 = -(a:k) := by
    change frobenius k 17 (-(a:k)) = _
    rw [map_neg,map_natCast]
  rw [show ev (X:k[X]) [a,1] = X - C (-(a:k)) by simp [ev,add_comm]]
  exact h.double _ he swapped

theorem realize_fiber [IsAlgClosed k] (t : Fin 18) (swapped : Bool) :
    Realizes (if t.val = 17 then (X:k[X])^7 + X else family (t.val:k))
      (liftLengths t.val swapped) := by
  have he := tested t
  simp only [test,Bool.and_eq_true,List.all_eq_true] at he
  have h : Realizes (ev (X:k[X]) (simple t.val)) (lengths t.val) :=
    realize_simple _ he.2.2
  rw [factorization, liftLengths,repeatedFactor]
  by_cases ht : t.val = 11
  · rw [if_pos ht,if_pos (Or.inl ht)]
    exact h.repeated 2 swapped
  rw [if_neg ht]
  by_cases hu : t.val = 12
  · rw [if_pos hu,if_pos (Or.inr hu)]
    exact h.repeated 8 swapped
  rw [if_neg hu,if_neg (not_or.mpr ⟨ht,hu⟩),ev_one,one_pow,one_mul]
  exact h

end Cycles

end Septic.HasseWitt
