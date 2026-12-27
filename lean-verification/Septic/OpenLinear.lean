import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Pi

/-! Записка 47. После сюръективной линейной подстановки над M
ненулевой многочлен можно сделать ненулевым выбором коэффициентов
из любого бесконечного подполя k. -/
namespace Septic
open MvPolynomial Finset
variable {k M ι τ : Type} [Field k] [Field M] [Algebra k M]

theorem dense_coefficients (k : Type) [Field k] [Algebra k M] [Infinite k]
    {p : MvPolynomial ι M} (hp : p ≠ 0) : ∃ c : ι → k, eval (algebraMap k M ∘ c) p ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap k M))
    (fun _ => Set.infinite_range_of_injective (algebraMap k M).injective)
  intro x hx
  choose c hc using fun i => hx i (Set.mem_univ _)
  have he : algebraMap k M ∘ c = x := funext hc
  rw [← he,h,map_zero]

theorem linear_substitution [Fintype ι] (f : (ι → M) →ₗ[M] (τ → M))
    (p : MvPolynomial τ M) : ∃ q : MvPolynomial ι M, ∀ c : ι → M, eval c q = eval (f c) p := by
  classical
  let e (i : ι) : ι → M := Pi.single i 1
  let g (j : τ) : MvPolynomial ι M := ∑ i, X i * C (f (e i) j)
  refine ⟨bind₁ g p,fun c => ?_⟩
  have hc : ∑ i, c i • e i = c := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  have hg : (fun j => eval c (g j)) = f c := by
    funext j
    have hh := congrFun (congrArg f hc) j
    simpa [g,map_sum,Finset.sum_apply] using hh
  exact (eval₂Hom_bind₁ (RingHom.id M) c g p).trans (congrArg (fun z => eval z p) hg)

theorem open_linear (k : Type) [Field k] [Algebra k M] [Infinite k] [Fintype ι]
    {f : (ι → M) →ₗ[M] (τ → M)} (hf : Function.Surjective f)
    {p : MvPolynomial τ M} (hp : p ≠ 0) : ∃ c : ι → k, eval (f (algebraMap k M ∘ c)) p ≠ 0 := by
  letI : Infinite M := Infinite.of_injective _ (algebraMap k M).injective
  obtain ⟨q,hq⟩ := linear_substitution f p
  have hn : q ≠ 0 := by
    intro he
    apply hp
    apply MvPolynomial.funext
    intro x
    obtain ⟨c,rfl⟩ := hf x
    rw [← hq,he,map_zero,map_zero]
  obtain ⟨c,hc⟩ := dense_coefficients k hn
  exact ⟨c,by rwa [← hq]⟩

end Septic
