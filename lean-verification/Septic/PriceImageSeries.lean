import Septic.PriceRatioAction

/-! Записка 58. §8. Поле отношений и координатная серия образа без потери размерности. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {U : IntermediateField k D} {V : Submodule k D} {W : Submodule k U}
    {a b : D} {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}

structure ImageSeries (V : Submodule k D) (b : D) (U : IntermediateField k D)
    (W : Submodule k U) : Prop where
  ne : b ≠ 0
  one : (1:U) ∈ W
  gen : adjoin k (W : Set U) = ⊤
  mul : ∀ x ∈ W, x.val * b ∈ V
  cover : ∀ y ∈ V, ∃ x ∈ W, x.val * b = y

theorem image_series (hb : b ∈ V) (hn : b ≠ 0) :
    ∃ (U : IntermediateField k D) (W : Submodule k U), ImageSeries V b U W := by
  let U := adjoin k ((fun y => y / b) '' (V : Set D))
  let L : U →ₗ[k] D := (LinearMap.mulRight k b).comp U.val.toLinearMap
  let W := V.comap L
  have hc (y) (hy : y ∈ V) : y/b ∈ U := subset_adjoin _ _ ⟨y,hy,rfl⟩
  have hw (y) (hy : y ∈ V) : (⟨y/b,hc y hy⟩ : U) ∈ W := by
    change y/b*b ∈ V
    rwa [div_mul_cancel₀ _ hn]
  refine ⟨U,W,hn,?_,?_,fun _ h => h,fun y hy => ⟨_,hw y hy,div_mul_cancel₀ _ hn⟩⟩
  · change (1:D)*b ∈ V
    rwa [one_mul]
  apply lift_injective U
  rw [lift_adjoin,lift_top]
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  apply adjoin_le_iff.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact subset_adjoin _ _ ⟨_,hw y hy,rfl⟩

namespace ImageSeries

theorem base (h : ImageSeries V b U W) : b ∈ V := by
  simpa using h.mul _ h.one

theorem ratio (h : ImageSeries V b U W) (ha : a ∈ V) : a/b ∈ U := by
  obtain ⟨x,_,rfl⟩ := h.cover _ ha
  rw [mul_div_cancel_right₀ _ h.ne]
  exact x.property

theorem linear (h : ImageSeries V b U W) : Nonempty (W ≃ₗ[k] V) := by
  let L : W →ₗ[k] D :=
    (LinearMap.mulRight k b).comp (U.val.toLinearMap.comp W.subtype)
  let F : W →ₗ[k] V := L.codRestrict V fun x => h.mul _ x.property
  refine ⟨LinearEquiv.ofBijective F ⟨?_,?_⟩⟩
  · intro x y he
    exact Subtype.ext (Subtype.ext (mul_right_cancel₀ h.ne (congrArg Subtype.val he)))
  intro y
  obtain ⟨x,hx,he⟩ := h.cover _ y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem stable (h : ImageSeries V b U W) (hs : ∀ g, ∀ x ∈ V, τ g x ∈ V) (g : G) :
    ∀ x ∈ U, τ g x ∈ U := by
  have he : adjoin k (Subtype.val '' (W : Set U)) = U := by rw [← lift_adjoin,h.gen,lift_top]
  have hl : U ≤ U.comap (τ g).toAlgHom := by
    refine he.ge.trans (adjoin_le_iff.mpr ?_)
    rintro _ ⟨x,hx,rfl⟩
    change τ g x.val ∈ U
    have hu := U.div_mem (h.ratio (hs g _ (h.mul x hx))) (h.ratio (hs g _ h.base))
    rw [div_div_div_cancel_right₀ h.ne,map_mul,mul_div_cancel_right₀ _
      ((map_ne_zero_iff (τ g) (τ g).injective).mpr h.ne)] at hu
    exact hu
  exact fun _ hx => hl hx

end ImageSeries

end Septic.Price
