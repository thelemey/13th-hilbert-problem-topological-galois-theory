import Mathlib.Tactic.IntervalCases
import Septic.PriceShortOrbit
import Septic.PriceCycleOrders

/-! Записка 58. §9. Эффективные инвариантные дивизоры в стандартной проективной размерности. -/
namespace Septic.Price
open Finset MulAction
open scoped Classical
variable {X H : Type} [Group H] [Finite H] [MulAction H X]
    {f : X → ℕ} {S : Finset X} {d : ℕ}

def Realized (H X : Type) [Group H] [MulAction H X] (m : ℕ) : Prop :=
  ∃ (f : X → ℕ) (T : Finset X), (∀ g : H, ∀ x, f (g • x) = f x) ∧
    (∀ x, 0 < f x → x ∈ T) ∧ ∑ x ∈ T, f x = m

theorem Realized.lower {m : ℕ} (hm : Realized H X m) (hp : 0 < m)
    (hd : ∀ x : X, d ≤ Nat.card (orbit H x)) : d ≤ m := by
  obtain ⟨f,T,hf,ht,rfl⟩ := hm
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  have hg (g : H) : 0 < f (g • x) := by rw [hf];omega
  exact (hd x).trans (full_orbit_le f (fun g => ht _ (hg g)) hg)

theorem Realized.small {m : ℕ} (hm : Realized H X m) (hp : 0 < m)
    (hd : ∀ x : X, d ≤ Nat.card (orbit H x)) (hu : m < 2*d) :
    ∃ x : X, m = Nat.card (orbit H x) := by
  obtain ⟨f,T,hf,ht,rfl⟩ := hm
  exact one_orbit f hf hd ht hp hu

def SevenLengths (H X : Type) [Group H] [MulAction H X] (alt : Bool) (b : ℕ) : Prop :=
  ∀ x : X, ∃ e ∈ orders 7 alt, Nat.card (orbit H x) * e = b

omit [Finite H] in
theorem a7_length (ho : SevenLengths H X true 2520) (x : X) :
    360 ≤ Nat.card (orbit H x) := by
  obtain ⟨e,he,hc⟩ := ho x
  have ht := List.mem_toFinset.mpr he
  rw [order_lists.2.2.2.1] at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

omit [Finite H] in
theorem s7_length (ho : SevenLengths H X false 5040) (x : X) :
    Nat.card (orbit H x) ∈ [420,504,720] ∨ 840 ≤ Nat.card (orbit H x) := by
  obtain ⟨e,he,hc⟩ := ho x
  have ht := List.mem_toFinset.mpr he
  rw [order_lists.2.2.2.2] at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  simp only [List.mem_cons,List.mem_singleton]
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem s7_effective {m : ℕ} (ho : SevenLengths H X false 5040)
    (hm : Realized H X m) (hp : 0 < m) (hu : m < 840) :
    m = 420 ∨ m = 504 ∨ m = 720 := by
  have hl (x : X) : 420 ≤ Nat.card (orbit H x) := by
    have := s7_length ho x
    simp only [List.mem_cons,List.mem_singleton] at this
    omega
  obtain ⟨x,rfl⟩ := hm.small hp hl hu
  simpa only [List.mem_cons,List.mem_singleton] using (s7_length ho x).resolve_right (not_le_of_gt hu)

theorem a7_block {m j : ℕ} (ho : SevenLengths H X true 2520) (hp : 0 < m)
    (hu : m < 60) (hj : 0 < j) (hl : j ≤ 6) : ¬ Realized H X (j*m) := by
  intro hm
  have := hm.lower (Nat.mul_pos hj hp) (a7_length ho)
  have := Nat.mul_le_mul_right m hl
  omega

theorem s7_block {m : ℕ} (ho : SevenLengths H X false 5040) (hp : 0 < m)
    (hu : m < 120) (h7 : Realized H X (7*m)) {j : ℕ}
    (hj : 0 < j) (hl : j ≤ 6) : ¬ Realized H X (j*m) := by
  intro hm
  have he := s7_effective ho h7 (by omega) (by omega)
  have ht := Nat.mul_le_mul_right m hl
  have hf := s7_effective ho hm (Nat.mul_pos hj hp) (by omega)
  interval_cases j <;> omega

end Septic.Price
