import Septic.HasseResidueBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Записка 55. §7. Совместимые подъёмы вычетов образуют промежуточное поле. Достаточно проверить перестановку на образующих. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}
open IntermediateField Module
variable (h : BaseResidue K k V)
    (hl : ∀ b : k, ∃ a : K, Reduces V (algebraMap K M a) (algebraMap k (Resid V) b))
    (σ : M ≃ₐ[K] M) (τ : Resid V ≃ₐ[k] Resid V)

def liftable (hl : ∀ b : k, ∃ a : K, Reduces V (algebraMap K M a) (algebraMap k (Resid V) b))
    (σ : M ≃ₐ[K] M) (τ : Resid V ≃ₐ[k] Resid V) : IntermediateField k (Resid V) where
  carrier := {a | ∃ x : M, Reduces V x a ∧ Reduces V (σ x) (τ a)}
  add_mem' := by
    rintro a b ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨x+y,hx.add hy,by rw [map_add,map_add];exact hx'.add hy'⟩
  mul_mem' := by
    rintro a b ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨x*y,hx.mul hy,by rw [map_mul,map_mul];exact hx'.mul hy'⟩
  algebraMap_mem' := by
    intro b
    obtain ⟨a,ha⟩ := hl b
    exact ⟨_,ha,by rw [σ.commutes,τ.commutes];exact ha⟩
  inv_mem' := by
    rintro a ⟨x,hx,hx'⟩
    by_cases ha : a = 0
    · subst a
      rw [inv_zero]
      exact ⟨0,Reduces.zero V,by rw [map_zero,map_zero];exact Reduces.zero V⟩
    refine ⟨x⁻¹,hx.inv ha,?_⟩
    rw [map_inv₀,map_inv₀]
    exact hx'.inv ((map_ne_zero_iff τ τ.injective).mpr ha)

include hl in
theorem lifts_generated {α : Type} {x : α → M} {y : α → Resid V}
    (hy : ∀ i, Reduces V (x i) (y i)) (hp : ∀ i, Reduces V (σ (x i)) (τ (y i))) :
    adjoin k (Set.range y) ≤ liftable hl σ τ := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨x i,hy i,hp i⟩

include hl h in
theorem BaseResidue.on_generators [FiniteDimensional K M] [FiniteDimensional k (Resid V)]
    (hn : finrank K M ≤ finrank k (Resid V)) {α : Type} {x : α → M} {y : α → Resid V}
    (hy : ∀ i, Reduces V (x i) (y i)) (hp : ∀ i, Reduces V (σ (x i)) (τ (y i)))
    (hg : adjoin k (Set.range y) = ⊤) {w : M} {a : Resid V} (hw : Reduces V w a) :
    Reduces V (σ w) (τ a) := by
  let b := finBasis k (Resid V)
  have he := lifts_generated hl σ τ hy hp
  rw [hg] at he
  have ht (i) : ∃ v, Reduces V v (b i) ∧ Reduces V (σ v) (τ (b i)) :=
    he (show b i ∈ (⊤ : IntermediateField k (Resid V)) by simp)
  choose u hu hv using ht
  exact h.compatible hu b.linearIndependent (by rw [Fintype.card_fin];exact hn) σ τ hv hw

end Septic.HasseWitt
