import Septic.CostAbsoluteLift

/-! Записка 60. §2. Подгруппа разложения и её действие на вычетах произвольного расширения Галуа. -/
namespace Septic.Cost
open Finset Torus IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K : IntermediateField k Ω}
    [IsGalois K Ω] {V : ValuationSubring Ω}

def absoluteDecomposition (K : IntermediateField k Ω) [IsGalois K Ω] (V : ValuationSubring Ω) :
    Subgroup (Ω ≃ₐ[K] Ω) where
  toSubmonoid := preservesZero V (overBase K)
  inv_mem' := by
    intro g hg x hx
    let T := {a | a ∈ Set.range (fun s : Ω ≃ₐ[K] Ω => s x) ∧ Reduces V a 0}
    haveI : Finite T := (finite_conjugates K x).subset (fun _ h => h.1 : T ⊆ _)
    have ht (a : T) : g a.val ∈ T := by
      obtain ⟨s,hs⟩ := a.property.1
      exact ⟨⟨g*s,congrArg g hs⟩,hg _ a.property.2⟩
    let f : T → T := fun a => ⟨g a.val,ht a⟩
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (g.injective (congrArg Subtype.val he))
    obtain ⟨a,ha⟩ := Finite.injective_iff_surjective.mp hi ⟨x,⟨1,rfl⟩,hx⟩
    have he : g a.val = x := congrArg Subtype.val ha
    change Reduces V (g.symm x) 0
    rw [← he,g.symm_apply_apply]
    exact a.property.2

theorem decomposition_inertial [Algebra k (Resid V)]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))
    (hs : Function.Surjective (algebraMap k (Resid V))) :
    Inertial V ((overBase K).comp (absoluteDecomposition K V).subtype) := by
  intro g a t ht
  obtain ⟨c,rfl⟩ := hs t
  have hh := ht.sub (hc c)
  rw [sub_self] at hh
  have he : Reduces V (overBase K g.val (a - algebraMap k Ω c)) 0 := g.property _ hh
  rw [map_sub,AlgEquiv.commutes] at he
  have hn := he.add (hc c)
  rw [sub_add_cancel,zero_add] at hn
  exact hn

theorem decomposition_lift [Algebra k (Resid V)] [Infinite k]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))
    (L : IntermediateField K Ω) (g : Ω ≃ₐ[K] Ω)
    (hg : ∀ a ∈ L, Reduces V a 0 → Reduces V (g a) 0) :
    ∃ s : absoluteDecomposition K V, ∀ a ∈ L, s.val a = g a := by
  obtain ⟨s,he,hs⟩ := absolute_lift hc L g hg
  exact ⟨⟨s,hs⟩,he⟩

end Septic.Cost
