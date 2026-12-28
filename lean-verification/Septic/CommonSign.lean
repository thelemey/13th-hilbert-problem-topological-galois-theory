import Septic.PureMonodromy
import Septic.SlotNorm
import Mathlib.FieldTheory.Galois.Infinite

/-! Записка 48. При любом выборе ранга ниже трёх деление на
произведение семи корней даёт элементы поля разложения. -/
namespace Septic
open IntermediateField Module
variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M]
    [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω] {v : Label → Ω}

theorem relabel_square [IsAlgClosure M Ω] {z : Label → M}
    (h : ∀ g : A7, ∃ τ : M ≃ₐ[k] M, ∀ i, τ (z i) = z (g • i))
    (he : ∀ i, v i^2 = algebraMap M Ω (z i)) : SquareMotion k v := by
  intro g
  obtain ⟨τ,hτ⟩ := h g
  let α := IsAlgClosure.equivOfEquiv Ω Ω τ.toRingEquiv
  have ha (x : M) : α (algebraMap M Ω x) = algebraMap M Ω (τ x) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω τ.toRingEquiv x
  have hk (a : k) : α (algebraMap k Ω a) = algebraMap k Ω a := by
    rw [IsScalarTower.algebraMap_apply k M Ω,ha,τ.commutes]
  refine ⟨AlgEquiv.ofRingEquiv hk,fun i => ?_⟩
  change v (g • i)^2 = α (v i^2)
  rw [he,he,ha,hτ]

theorem sign_product_fixed (σ : Ω ≃ₐ[M] Ω) (hs : SameSignClass (σ ∘ v) v) (i) :
    σ (v i/(∏ j, v j)) = v i/(∏ j, v j) := by
  rw [map_div₀,map_prod]
  rcases hs with h|h
  · have he (j) : σ (v j) = v j := congrFun h j
    simp only [he]
  · have he (j) : σ (v j) = (-1)*v j := (congrFun h j).trans (by simp)
    simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    norm_num

theorem common_sign_descent [CharZero Ω] [IsGalois M Ω] {z : Label → M}
    (h : SquareMotion k v) (he : ∀ i, v i^2 = algebraMap M Ω (z i))
    (hw : finrank Ω (logSpan k v) = 4) (hn : ∀ i, v i ≠ 0)
    (hi : Function.Injective (fun i => v i^2))
    (hd : DropsPair (logSpan k v) v) (i : Label) :
    ∃ a : M, algebraMap M Ω a = v i / (∏ j, v j) := by
  have hm : v i / (∏ j, v j) ∈ fixedField (⊤ : Subgroup (Ω ≃ₐ[M] Ω)) := by
    refine (mem_fixedField_iff _ _).mpr (fun σ _ => sign_product_fixed σ ?_ i)
    exact h.common hw hn hi hd (σ.restrictScalars k) (fun j => by
      change σ (v j) ^ 2 = v j ^ 2
      rw [← map_pow,he,σ.commutes])
  rw [InfiniteGalois.fixedField_bot] at hm
  exact mem_bot.mp hm

end Septic
