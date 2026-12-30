import Septic.TorusProducts

/-! Записка 60. §3. Ограничение размерности алгебры с заданными степенями образующих. -/
namespace Septic.Cost
open Finset Module
open scoped Classical
variable {B R : Type} [Field B] [CommRing R] [Algebra B R]
    {ι : Type} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)] {u : ι → R}

noncomputable def boxes (B : Type) [Field B] [Algebra B R] (m : ι → ℕ) (u : ι → R) :=
  Submodule.span B (Set.range fun s : (i : ι) → Fin (m i) => ∏ i, u i ^ (s i).val)

theorem power_in_box (h : ∀ i, ∃ a : B, u i ^ (m i) = algebraMap B R a)
    (n : ι → ℕ) : (∏ i, u i ^ n i) ∈ boxes B m u := by
  choose a ha using h
  let s (i) : Fin (m i) := ⟨n i % m i,Nat.mod_lt _ (NeZero.pos _)⟩
  let c (i) := a i ^ (n i / m i)
  have he (i) : u i ^ n i = u i ^ (s i).val * algebraMap B R (c i) := by
    conv_lhs => rw [← Nat.mod_add_div (n i) (m i),pow_add,pow_mul,ha]
    rw [show c i = a i ^ (n i / m i) from rfl,map_pow]
  simp only [he,prod_mul_distrib,← map_prod]
  rw [mul_comm,← Algebra.smul_def]
  exact (boxes B m u).smul_mem _ (Submodule.subset_span (Set.mem_range_self s))

theorem box_generator (h : ∀ i, ∃ a : B, u i ^ (m i) = algebraMap B R a)
    (j : ι) (x : R) (hx : x ∈ boxes B m u) : u j * x ∈ boxes B m u := by
  unfold boxes at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s,rfl⟩
    have hh := power_in_box h (fun i => (if i = j then 1 else 0) + (s i).val)
    simp only [pow_add,prod_mul_distrib] at hh
    simpa using hh
  · rw [mul_zero];exact zero_mem _
  · intro a b _ _ ha hb
    rw [mul_add];exact add_mem ha hb
  intro a b _ hb
  rw [mul_smul_comm]
  exact (boxes B m u).smul_mem a hb

theorem box_bound (h : ∀ i, ∃ a : B, u i ^ (m i) = algebraMap B R a) :
    (Algebra.adjoin B (Set.range u)).toSubmodule ≤ boxes B m u := by
  intro x hx
  have hh : ∀ t ∈ boxes B m u, x*t ∈ boxes B m u := by
    change x ∈ Algebra.adjoin B (Set.range u) at hx
    induction hx using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha;exact box_generator h i
    | algebraMap a =>
      intro t ht
      rw [← Algebra.smul_def]
      exact (boxes B m u).smul_mem _ ht
    | add a b _ _ ha hb =>
      intro t ht
      rw [add_mul];exact add_mem (ha t ht) (hb t ht)
    | mul a b _ _ ha hb =>
      intro t ht
      rw [mul_assoc];exact ha _ (hb _ ht)
  simpa only [mul_one] using hh 1 (by simpa using power_in_box h (fun _ => 0))

theorem kummer_size (h : ∀ i, ∃ a : B, u i ^ (m i) = algebraMap B R a) :
    FiniteDimensional B (Algebra.adjoin B (Set.range u)) ∧
      finrank B (Algebra.adjoin B (Set.range u)) ≤ ∏ i, m i := by
  let V := boxes B m u
  letI : FiniteDimensional B V := Module.Finite.span_of_finite B (Set.finite_range _)
  let j := Submodule.inclusion (box_bound h)
  have hj : Function.Injective j := Submodule.inclusion_injective _
  refine ⟨FiniteDimensional.of_injective j hj, (LinearMap.finrank_le_finrank_of_injective hj).trans ?_⟩
  have hh : finrank B V ≤ Fintype.card ((i : ι) → Fin (m i)) :=
    finrank_range_le_card (R:=B) (fun s : (i : ι) → Fin (m i) => ∏ i, u i ^ (s i).val)
  simpa [Fintype.card_pi] using hh

end Septic.Cost
