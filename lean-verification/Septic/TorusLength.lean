import Septic.TorusLower
import Septic.TorusEquation
import Mathlib.Algebra.Order.Floor.Div

/-! Записка 57. §2. Оптимальная длина при ограничении на шаг и любая выбранная ветвь уравнения. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable [IsAlgClosed k] [CharZero k] [CharZero Ω] {u : List ℕ}

def LengthLE (K L : IntermediateField k Ω) (d s : ℕ) : Prop :=
  ∃ u : List ℕ, u.length ≤ s ∧ (∀ i ∈ u, i ≤ d) ∧ Dominates K L u

theorem cost_bound {d : ℕ} (h : ∀ i ∈ u, i ≤ d) : u.sum ≤ u.length*d := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu)))
      (h _ (List.mem_cons_self ..))

include hi hy

theorem length_iff (d s : ℕ) :
    LengthLE (generated k x) (generated k y) d s ↔ n ≤ s*d := by
  constructor
  · rintro ⟨u,hl,hd,h⟩
    exact (lower hi hy h).trans ((cost_bound hd).trans (Nat.mul_le_mul_right d hl))
  intro h
  exact ⟨List.replicate s d,by simp,fun _ hh => (List.eq_of_mem_replicate hh).le,
    uniform_upper hi hy d s h⟩

theorem optimal_length {d : ℕ} (hd : 0 < d) :
    IsLeast {s | LengthLE (generated k x) (generated k y) d s} (n ⌈/⌉ d) := by
  have he (s : ℕ) : LengthLE (generated k x) (generated k y) d s ↔ n ⌈/⌉ d ≤ s := by
    rw [length_iff hi hy,ceilDiv_le_iff_le_mul hd,mul_comm]
  exact ⟨(he _).mpr le_rfl,fun _ hs => (he _).mp hs⟩

theorem one_step (d : ℕ) :
    (∃ E, Move (generated k x) E d ∧ generated k y ≤ E) ↔ n ≤ d := by
  constructor
  · rintro ⟨E,hm,hl⟩
    simpa using lower hi hy (u:=[d]) ⟨E,.cons hm (.nil _),hl⟩
  intro hd
  obtain ⟨E,hr,hl⟩ := upper hi hy [d] (by simpa)
  cases hr with
  | cons hm ht =>
    cases ht
    exact ⟨E,hm,hl⟩

theorem root_cost {z : Ω} (hz : (poly y).eval z = 0) (u : List ℕ) :
    (∃ E, Route (generated k x) E u ∧ z ∈ E) ↔ n ≤ u.sum := by
  obtain ⟨b,rfl⟩ := (poly_roots y z).mp hz
  rw [← exact_cost hi hy]
  have hg : generated k y = generated k x ⊔ k⟮wave y b⟯ := by
    rw [← radical_eq hy k,← primitive hi hy b,restrictScalars_adjoin_eq_sup]
  rw [hg]
  constructor
  · rintro ⟨E,hr,hz⟩
    exact ⟨E,hr,sup_le hr.le (adjoin_simple_le_iff.mpr hz)⟩
  rintro ⟨E,hr,hl⟩
  exact ⟨E,hr,adjoin_simple_le_iff.mp (le_sup_right.trans hl)⟩

end Septic.Torus
