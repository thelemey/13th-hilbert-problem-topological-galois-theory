import Septic.TorusSplitting

/-! Записка 57. §3. Алгебра с n образующими, квадраты которых скалярны, имеет размерность не выше 2ⁿ. -/
namespace Septic.Torus
open Finset Module
open scoped Classical
variable {B A : Type} [Field B] [CommRing A] [Algebra B A] {n : ℕ} {u : Fin n → A}

noncomputable def squareSpan (B : Type) [Field B] [Algebra B A] (u : Fin n → A) :
    Submodule B A :=
  Submodule.span B (Set.range fun s : Finset (Fin n) => ∏ i ∈ s, u i)

theorem product_mem (B : Type) [Field B] [Algebra B A] (u : Fin n → A) (s : Finset (Fin n)) :
    ∏ i ∈ s, u i ∈ squareSpan B u :=
  Submodule.subset_span (Set.mem_range_self s)

theorem generator_mem (h : ∀ i, ∃ a : B, u i ^ 2 = algebraMap B A a)
    (i : Fin n) (x : A) (hx : x ∈ squareSpan B u) : u i * x ∈ squareSpan B u := by
  let V := squareSpan B u
  unfold squareSpan at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s,rfl⟩
    by_cases hi : i ∈ s
    · obtain ⟨a,ha⟩ := h i
      change u i * ∏ j ∈ s, u j ∈ V
      rw [← mul_prod_erase s u hi,← mul_assoc,← pow_two,ha,← Algebra.smul_def]
      exact V.smul_mem a (product_mem B u _)
    simpa [prod_insert hi] using product_mem B u (insert i s)
  · rw [mul_zero];exact V.zero_mem
  · intro a b _ _ ha hb
    rw [mul_add];exact V.add_mem ha hb
  intro a b _ hb
  rw [mul_smul_comm]
  exact V.smul_mem a hb

theorem adjoin_le_squareSpan (h : ∀ i, ∃ a : B, u i ^ 2 = algebraMap B A a) :
    (Algebra.adjoin B (Set.range u)).toSubmodule ≤ squareSpan B u := by
  intro x hx
  have hh : ∀ t ∈ squareSpan B u, x*t ∈ squareSpan B u := by
    change x ∈ Algebra.adjoin B (Set.range u) at hx
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact generator_mem h i
    | algebraMap a =>
      intro t ht
      rw [← Algebra.smul_def]
      exact (squareSpan B u).smul_mem _ ht
    | add a b _ _ ha hb =>
      intro t ht
      rw [add_mul]
      exact (squareSpan B u).add_mem (ha t ht) (hb t ht)
    | mul a b _ _ ha hb =>
      intro t ht
      rw [mul_assoc]
      exact ha _ (hb _ ht)
  simpa only [mul_one] using hh 1 (by simpa using product_mem B u ∅)

theorem square_size (h : ∀ i, ∃ a : B, u i ^ 2 = algebraMap B A a) :
    FiniteDimensional B (Algebra.adjoin B (Set.range u)) ∧
      finrank B (Algebra.adjoin B (Set.range u)) ≤ 2 ^ n := by
  let V := squareSpan B u
  letI : FiniteDimensional B V := Module.Finite.span_of_finite B (Set.finite_range _)
  let j := Submodule.inclusion (adjoin_le_squareSpan h)
  have hj : Function.Injective j := Submodule.inclusion_injective _
  refine ⟨FiniteDimensional.of_injective j hj, (LinearMap.finrank_le_finrank_of_injective hj).trans ?_⟩
  have hh : finrank B V ≤ Fintype.card (Finset (Fin n)) :=
    finrank_range_le_card (R:=B) (fun s : Finset (Fin n) => ∏ i ∈ s, u i)
  simpa using hh

end Septic.Torus
