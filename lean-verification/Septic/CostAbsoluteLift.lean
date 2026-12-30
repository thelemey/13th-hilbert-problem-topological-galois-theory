import Septic.CostSingleLift

/-! Записка 60. §2. Продолжение в группу разложения на всём, возможно бесконечном, расширении Галуа. -/
namespace Septic.Cost
open Finset Torus IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K : IntermediateField k Ω}
    [IsGalois K Ω] {V : ValuationSubring Ω}
open HasseWitt
variable [Algebra k (Resid V)] [Infinite k]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))

include hc

open Filter

theorem absolute_lift (L : IntermediateField K Ω) (g : Ω ≃ₐ[K] Ω)
    (hg : ∀ a ∈ L, Reduces V a 0 → Reduces V (g a) 0) :
    ∃ s : Ω ≃ₐ[K] Ω, (∀ a ∈ L, s a = g a) ∧ ∀ x, Reduces V x 0 → Reduces V (s x) 0 := by
  let H := L.fixingSubgroup
  have hh : ∀ a ∈ fixedField H, Reduces V a 0 → Reduces V (g a) 0 := by
    rw [show fixedField H = L from InfiniteGalois.fixedField_fixingSubgroup L]
    exact hg
  have hf (S : Finset Ω) : ∃ h : H, ∀ a ∈ S, Reduces V a 0 → Reduces V ((g * h.val) a) 0 := by
    obtain ⟨x,hx,he⟩ := combine_small hc K S
    obtain ⟨h,hh'⟩ := single_lift hc H g hh x hx
    exact ⟨h,he _ hh'⟩
  choose h hs using hf
  let u := Ultrafilter.of (atTop : Filter (Finset Ω))
  obtain ⟨s,he⟩ := galois_limit u (fun S => g * (h S).val)
  refine ⟨s,fun a ha => ?_,fun x hx => ?_⟩
  · obtain ⟨S,hS⟩ := (he a).exists
    rw [← hS,AlgEquiv.mul_apply,(mem_fixingSubgroup_iff L _).mp (h S).property a ha]
  have hl : ∀ᶠ S in (u : Filter (Finset Ω)), {x} ≤ S :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨S,hS,heq⟩ := (hl.and (he x)).exists
  rw [← heq]
  exact hs S x (hS (mem_singleton_self x)) hx

end Septic.Cost
