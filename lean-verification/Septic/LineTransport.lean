import Septic.EvenBound
import Septic.PoleImages

/-! Записка 51. Перенос кратностей и обоих множеств при полулинейных автоморфизмах. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {σ : M ≃+* M} {τ : F ≃+* F}
    (hc : ∀ a : F, σ (algebraMap F M a) = algebraMap F M (τ a))
include hc

theorem line_pull (hv : CurvePlace F v) : CurvePlace F (v.comap σ.toRingHom) := by
  refine ⟨hv.1.comp σ.surjective,fun a => ?_⟩
  change v (σ (algebraMap F M a)) ≤ 1
  rw [hc]
  exact hv.2 _

theorem mult_pull (v : Valuation M ℤᵐ⁰) (x : M) (a : Option F) :
    mult x a (v.comap σ.toRingHom) = mult (σ x) (a.map τ) v := by
  cases a with
  | none => rfl
  | some a =>
    change (- (v (σ (algebraMap F M a - x))).log).toNat = _
    rw [map_sub,hc]
    rfl

theorem line_inverse (a : F) :
    σ.symm (algebraMap F M a) = algebraMap F M (τ.symm a) := by
  apply σ.injective
  rw [σ.apply_symm_apply,hc,τ.apply_symm_apply]

theorem even_map (ha : a ∈ evenValues F x) : a.map τ ∈ evenValues F (σ x) := by
  intro v hv
  rw [← mult_pull hc]
  exact ha _ (line_pull hc hv)

theorem poles_map {g : A7} (hs : ∀ i, σ (X i) = X (g • i)) (ha : a ∈ poleImages F X i) :
    a.map τ ∈ poleImages F X (g • i) := by
  obtain ⟨v,hv,hm,j,hj⟩ := ha
  refine ⟨_,line_pull (line_inverse hc) hv,?_,g • j,?_⟩
  · rw [mult_pull (line_inverse hc),← hs,σ.symm_apply_apply]
    cases a <;> simpa only [Option.map_none,Option.map_some,τ.symm_apply_apply] using hm
  rw [← hs]
  change 1 < v (σ.symm (σ _))
  rwa [σ.symm_apply_apply]

end Septic.Parameters
