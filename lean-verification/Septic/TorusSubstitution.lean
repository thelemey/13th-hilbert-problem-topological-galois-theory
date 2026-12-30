import Septic.TorusModel

/-! Записка 57. §4. Изоморфизм конечных алгебр при замене корней, допускающей полиномиальное восстановление. -/
namespace Septic.Torus
open Finset Module
open scoped Classical TensorProduct
variable {B C Ω : Type} [Field B] [Field C] [Field Ω] [Algebra B C] [Algebra B Ω]
    [Algebra C Ω] [IsScalarTower B C Ω] {ι : Type} [Fintype ι] {n : ℕ}

open Polynomial

theorem substitution {p : Polynomial C} {q : Polynomial B} {z w : ι → Ω}
    (hp : p.map (algebraMap C Ω) = pointsPolynomial univ z)
    (hq : q.map (algebraMap B Ω) = pointsPolynomial univ w)
    (hi : Function.Injective z) (r : Polynomial C) (h : ∀ i, aeval (w i) r = z i) :
    Nonempty (C ⊗[B] AdjoinRoot q ≃ₐ[C] AdjoinRoot p) := by
  obtain ⟨ha,hb⟩ := sample_size hp
  obtain ⟨hc,hd⟩ := sample_size hq
  let f : C ⊗[B] AdjoinRoot q →ₐ[C] (ι → Ω) :=
    Algebra.TensorProduct.lift (Algebra.ofId C _) (sample hq) (fun _ _ => Commute.all _ _)
  have hw : w ∈ f.range := by
    refine ⟨(1:C) ⊗ₜ[B] AdjoinRoot.root q,?_⟩
    change algebraMap C (ι → Ω) 1 * sample hq (AdjoinRoot.root q) = w
    rw [map_one,one_mul,sample_generator]
  have hz : z ∈ f.range := by
    have hh (P : Polynomial C) : (fun i => aeval (w i) P) ∈ f.range := by
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add]
        exact add_mem hp hq
      | monomial n a =>
        simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
        exact mul_mem (f.range.algebraMap_mem a) (pow_mem hw n)
    exact (funext h) ▸ hh r
  have ht : finrank C (C ⊗[B] AdjoinRoot q) ≤ finrank C (AdjoinRoot p) := by
    rw [model_rank,hd,hb]
  obtain ⟨e,_⟩ := same_range _ _ (sample_injective hp hi) (sample_range hp f hz) ht
  exact ⟨e⟩

end Septic.Torus
