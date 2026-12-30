import Septic.CostCutReduce

/-! Записка 60. §4. Разделённые разности степенных сумм над кольцом нормирования. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}
    {s t : Fin (m+1) → M} {e : Fin m ⊕ Fin r ≃ Fin n}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

theorem power_linear {a b c : M} {p q : Resid V}
    (ha : Reduces V a p) (hb : Reduces V b p)
    (hd : Reduces V (c*(a-b)) q) (j : ℕ) :
    Reduces V (c*(a^(j+1)-b^(j+1))) (((j:Resid V)+1)*(q*p^j)) := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    have he := (hd.mul (ha.pow (j+1))).add (hb.mul ih)
    rw [show c*(a-b)*a^(j+1)+b*(c*(a^(j+1)-b^(j+1))) =
      c*(a^(j+1+1)-b^(j+1+1)) by ring] at he
    convert he using 1
    push_cast
    ring

theorem moments_linear {a b : Fin n → M} {c : M} {p q : Fin n → Resid V}
    [CharZero (Resid V)] (ha : Moments m a) (hb : Moments m b)
    (h₁ : ∀ i, Reduces V (a i) (p i)) (h₂ : ∀ i, Reduces V (b i) (p i))
    (hd : ∀ i, Reduces V (c*(a i-b i)) (q i)) (j : Fin m) :
    ∑ i, q i * p i ^ j.val = 0 := by
  have he := Reduces.sum univ fun i => power_linear (h₁ i) (h₂ i) (hd i) j.val
  rw [← mul_sum,sum_sub_distrib,ha j,hb j,sub_self,mul_zero,← mul_sum] at he
  exact (mul_eq_zero.mp (he.unique (Reduces.zero V))).resolve_left
    (by exact_mod_cast Nat.succ_ne_zero j.val)

theorem grid_linear [CharZero M] (h : Sol (grid M e) t) (hr : 0 < r)
    (hs : s 0 = 0)
    (hd : ∀ j : Fin m, ∑ i, cut s (grid M e i) * cut t (grid M e i) ^ j.val = 0) :
    s = 0 := by
  have hz : headValues s = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (h.special.injective hr)
    intro j
    have he := hd j
    rw [grid_sum e (fun a => cut s a * cut t a ^ j.val),cut_zero,hs,zero_mul,mul_zero,
      add_zero] at he
    exact he
  exact head_zero hs (fun i => congrFun hz i)

end Septic.Cost
