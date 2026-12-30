import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 61. §3. Линейное деление на общий множитель, включая случай отрицательной границы степени. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {M U : Type} [Field M] [AddCommGroup U] [Module M U]
    {f : M[X]} {n d : ℕ} {L : U →ₗ[M] M[X]}

theorem linear_quotient (hf : f ≠ 0) (hn : f.natDegree = n)
    (hd : ∀ u, (L u).natDegree ≤ d) (hv : ∀ u, f ∣ L u) (hi : Function.Injective L) :
    ∃ Q : U →ₗ[M] degreeLT M (d+1-n), Function.Injective Q ∧
      ∀ u, L u = f * (Q u).val := by
  choose q hq using hv
  have hh (u : U) : q u ∈ degreeLT M (d+1-n) := by
    by_cases hz : q u = 0
    · rw [hz]; exact zero_mem _
    have ht := hd u
    rw [hq,natDegree_mul hf hz,hn] at ht
    rw [mem_degreeLT,degree_eq_natDegree hz,Nat.cast_lt]
    omega
  let Q : U →ₗ[M] degreeLT M (d+1-n) :=
    { toFun := fun u => ⟨q u,hh u⟩
      map_add' := fun u v => by
        apply Subtype.ext
        change q (u+v) = q u + q v
        apply mul_left_cancel₀ hf
        rw [mul_add,← hq,← hq,← hq,map_add]
      map_smul' := fun c u => by
        apply Subtype.ext
        change q (c • u) = c • q u
        apply mul_left_cancel₀ hf
        rw [mul_smul_comm,← hq,← hq,map_smul] }
  refine ⟨Q,?_,hq⟩
  intro u v he
  apply hi
  rw [hq,hq,show q u = q v from congrArg Subtype.val he]

theorem quotient_bound (hf : f ≠ 0) (hn : f.natDegree = n)
    (hd : ∀ u, (L u).natDegree ≤ d) (hv : ∀ u, f ∣ L u) (hi : Function.Injective L) :
    finrank M U ≤ d+1-n := by
  obtain ⟨Q,hq,_⟩ := linear_quotient hf hn hd hv hi
  let e := degreeLTEquiv M (d+1-n)
  have ht := LinearMap.finrank_le_finrank_of_injective
    (f:=e.toLinearMap.comp Q) (e.injective.comp hq)
  rwa [finrank_pi,Fintype.card_fin] at ht

end Septic.Motions
