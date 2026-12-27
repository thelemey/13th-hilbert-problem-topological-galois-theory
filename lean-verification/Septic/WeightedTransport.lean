import Septic.OrdinaryBalance
import Septic.FiberGenus

/-! Записка 46. Для каждого элемента A₇ фиксируем один автоморфизм.
Перенос нормированных мест обратим и сохраняет порядок диагонали. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

theorem FiberFamily.weighted_transport
    (h : FiberFamily (fiberBase k y) S id y t p q s g)
    (c : CoversDiagonal (fiberBase k y) S id p q) (r : Realizes k y)
    (hi : Function.Injective y)
    (hd : ∀ w ∈ diagonalSet S id p q, ProfileAt w y t p q (d w))
    (ho : ∀ w ∈ diagonalSet S id p q, (d w).mark = none) :
    WeightedOrbits (diagonalSet S id p q) d (fun w => diagonalOrder w p q) := by
  intro a
  obtain ⟨σ,hσ⟩ := r a
  have hh (i : Label) : σ.symm (y i) = y (a⁻¹ • i) := by
    apply σ.injective
    rw [σ.apply_symm_apply,hσ,smul_inv_smul]
  let f (w : Valuation M ℤᵐ⁰) := w.comap σ.symm.toRingEquiv.toRingHom
  have he (w : Valuation M ℤᵐ⁰) (x : M) : f w (σ x) = w x :=
    congrArg w (σ.symm_apply_apply x)
  refine ⟨f,?_,fun w hw => ?_⟩
  · intro w _ u _ hu
    ext x
    exact (he w x).symm.trans ((congrArg (fun V : Valuation M ℤᵐ⁰ => V (σ x)) hu).trans
      (he u x))
  obtain ⟨hw',hm⟩ := mem_filter.mp hw
  have hc : ∀ b ∈ fiberBase k y, b ∈ (f w).valuationSubring :=
    fun b hb => h.constants w hw' _ (preserved_fiber_base hi hh r b hb)
  have hf : Function.Surjective (f w) := by
    intro b
    obtain ⟨x,hx⟩ := c.normalized w hw' b
    exact ⟨σ x,(he w x).trans hx⟩
  have R : RatioTransport w (f w) y a := RatioTransport.of_map hσ (he w)
  have hu := R.diag h.toBranchFiber (h.integral w hw') (h.sep w hw')
    (fun i => hc _ (h.labels i)) (constant_sep hc h.labels h.inj)
  have hm' : 0 < diagonalOrder (f w) p q := hu ▸ (show 0 < diagonalOrder w p q from hm)
  obtain ⟨u,hU,hu'⟩ := c.cover _ hf hc hm'
  have hv : f w ∈ S := (show u = f w from hu') ▸ hU
  have hv' : f w ∈ diagonalSet S id p q := mem_filter.mpr ⟨hv,hm'⟩
  have hp := R.carried h.toBranchFiber (h.integral w hw') (h.sep w hw')
    (h.integral _ hv) (h.sep _ hv) (hd w hw).intrinsic (hd _ hv').intrinsic
  refine ⟨hv',hu.symm,hp.2.2.resolve_right ?_⟩
  rintro ⟨i,hi,_⟩
  simp [ho _ hv'] at hi

end Septic
