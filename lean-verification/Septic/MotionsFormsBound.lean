import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Записка 61. §6. Достаточно высокие однородные компоненты содержатся в идеале системы без базисных точек. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k I J : Type} [Field k] [Fintype I]
    {H : J → MvPolynomial I k} {d : J → ℕ} {P : MvPolynomial I k}

theorem power_variables [IsAlgClosed k]
    (h : ∀ x : I → k, (∀ j, aeval x (H j) = 0) → x = 0) :
    ∃ b : I → ℕ, ∀ i, X i ^ b i ∈ Ideal.span (Set.range H) := by
  have he (i : I) : X i ∈ (Ideal.span (Set.range H)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=k),mem_vanishingIdeal_iff,zeroLocus_span]
    intro x hx
    rw [aeval_X,h x (fun j => hx _ (Set.mem_range_self j))]
    rfl
  choose b hb using fun i => (show ∃ a : ℕ, X i ^ a ∈ Ideal.span (Set.range H) from he i)
  exact ⟨b,hb⟩

theorem high_monomial {b : I → ℕ} (hb : ∀ i, X i ^ b i ∈ Ideal.span (Set.range H))
    {u : I →₀ ℕ} (hu : ∑ i, b i < u.degree) (c : k) :
    monomial u c ∈ Ideal.span (Set.range H) := by
  rw [Finsupp.degree_eq_sum] at hu
  obtain ⟨i,hi⟩ : ∃ i, b i < u i := by
    by_contra! h
    exact hu.not_ge (sum_le_sum fun i _ => h i)
  have he : Finsupp.single i (b i) ≤ u := Finsupp.single_le_iff.mpr hi.le
  have hm := Ideal.mul_mem_right (monomial (u - Finsupp.single i (b i)) c) _ (hb i)
  rwa [X_pow_eq_monomial,monomial_mul,add_tsub_cancel_of_le he,one_mul] at hm

theorem high_form {b : I → ℕ} (hb : ∀ i, X i ^ b i ∈ Ideal.span (Set.range H))
    {m : ℕ} (hm : ∑ i, b i < m) (hp : P.IsHomogeneous m) :
    P ∈ Ideal.span (Set.range H) := by
  rw [← P.support_sum_monomial_coeff]
  apply Ideal.sum_mem
  intro u hu
  have he : u.degree = m := by
    by_contra hn
    exact (mem_support_iff.mp hu) (hp.coeff_eq_zero hn)
  exact high_monomial hb (he.symm ▸ hm) _

end Septic.Motions
