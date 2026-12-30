import Septic.CostNormalize

/-! Записка 60. §4. Спуск алгебры к полю коэффициентов нормированного уравнения. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}
variable {m : ℕ} {t : Fin (m+1) → Ω}

open Polynomial Lagrange
variable [CharZero Ω] [IsAlgClosed Ω]

theorem compress_action (he : unorderedField k x ≤ E) (hi : Function.Injective x)
    (hj : Function.Injective y) (ht : Algebra.trdeg k (unorderedField k y) ≤ d)
    (h : ∀ σ : Ω ≃ₐ[E] Ω, ∃ e : Equiv.Perm (Fin n),
      (∀ i, σ (x i) = x (e i)) ∧ ∀ i, σ (y i) = y (e i)) :
    Descends E x d := by
  have hy : unorderedField k y ≤ E := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    apply fixed_over
    intro σ
    obtain ⟨e,_,hσ⟩ := h σ
    exact points_invariant σ.toRingEquiv.toRingHom e hσ j
  have hr (j) : (interpolate univ y x).coeff j ∈ E := by
    apply fixed_over
    intro σ
    obtain ⟨e,h₁,h₂⟩ := h σ
    exact interpolate_coeff hj σ.toRingEquiv.toRingHom e h₁ h₂ j
  exact compress he hi hy ht hr fun i => eval_interpolate_at_node x hj.injOn (mem_univ i)

theorem cut_descent [CharZero k] (hi : AlgebraicIndependent k x) (he : unorderedField k x ≤ E)
    (h : Sol x t) (ht : ∀ j, t j ∈ E) (hd : 0 < d) (hm : 0 < m)
    (hn : n = m + (d+1)) : Descends E x d := by
  let e : Fin m ⊕ Fin (d+1) ≃ Fin n := finSumFinEquiv.trans (finCongr hn.symm)
  obtain ⟨hu,hs⟩ := h.free hi e (by omega)
  have hj := normalized_injective (h.distinct hi e hm (by omega)) hs
  have hb := normalized_trdeg k hd hn h.2 hu hs
  apply compress_action he hi.injective hj hb
  intro σ
  obtain ⟨g,hg⟩ := root_permutation hi.injective he σ
  let f := σ.toRingEquiv.toRingHom
  have hf : f ∘ t = t := funext fun j => σ.commutes (⟨t j,ht j⟩ : E)
  refine ⟨g,hg,normalized_action f g ?_⟩
  intro i
  rw [Function.comp_apply,cut_map,hf,show f (x i) = x (g i) from hg i]
  rfl

end Septic.Cost
