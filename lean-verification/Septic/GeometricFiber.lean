import Septic.FiberTransport
import Septic.RankTransport
import Septic.TowerStep
import Septic.ConjugateConfiguration

/-! Записка 45. Геометрическое поле слоя в алгебраическом
замыкании исходного поля. Добавляем все элементы, алгебраические
над полем двойных отношений квадратов. -/
namespace Septic
open IntermediateField
variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]
    {y : Label → M} {G : IntermediateField k Ω}

theorem cross_field_map (j : M →ₐ[k] Ω) (y : Label → M) :
    crossField k (j ∘ y) = (crossField k y).map j := by
  have he : normalized (j ∘ y) = j ∘ normalized y := by
    funext i
    simp only [normalized,cross,Function.comp_apply,map_div₀,map_mul,map_sub]
  rw [crossField,he,Set.range_comp,← adjoin_map]

theorem fiber_base_lift (z : Label → G)
    (hc : fiberBase k (G.val ∘ z) ≤ G) :
    lift (fiberBase k z) = fiberBase k (G.val ∘ z) := by
  let C := crossField k (fun i => z i ^ 2)
  have he : crossField k (fun i => (G.val ∘ z) i ^ 2) = lift C := by
    rw [show (fun i => (G.val ∘ z) i ^ 2) = G.val ∘ (fun i => z i ^ 2) by
      funext i; simp only [Function.comp_apply,map_pow],cross_field_map]
    rfl
  have hh (a : G) : a ∈ fiberBase k z ↔ a.val ∈ fiberBase k (G.val ∘ z) := by
    change a ∈ algebraicClosure C G ↔ a.val ∈ algebraicClosure
      (crossField k (fun i => (G.val ∘ z) i ^ 2)) Ω
    rw [he,mem_algebraicClosure_iff,mem_algebraicClosure_iff,algebraic_lift]
    exact (isAlgebraic_algebraMap_iff (algebraMap G Ω).injective).symm
  apply le_antisymm
  · rintro a ⟨b,hb,rfl⟩
    exact (hh b).mp hb
  · intro a ha
    exact ⟨⟨a,hc ha⟩,(hh _).mpr ha,rfl⟩

noncomputable def geometricFiber (j : M →ₐ[k] Ω) (y : Label → M) :=
  fiberBase k (j ∘ y) ⊔ j.fieldRange

noncomputable def fiberEmbedding (j : M →ₐ[k] Ω) (y : Label → M) :
    M →ₐ[k] geometricFiber j y :=
  j.codRestrict (geometricFiber j y).toSubalgebra (fun a =>
    show j a ∈ geometricFiber j y from le_sup_right (a := fiberBase k (j ∘ y))
      (b := j.fieldRange) (show j a ∈ j.fieldRange from ⟨a,rfl⟩))

theorem geometric_constants (j : M →ₐ[k] Ω) (y : Label → M) :
    lift (fiberBase k (fiberEmbedding j y ∘ y)) = fiberBase k (j ∘ y) :=
  fiber_base_lift (fiberEmbedding j y ∘ y) (show fiberBase k (j ∘ y) ≤ geometricFiber j y
    from le_sup_left)

theorem geometric_closed [IsAlgClosed Ω] (j : M →ₐ[k] Ω) (y : Label → M) :
    IsAlgClosed (fiberBase k (fiberEmbedding j y ∘ y)) := by
  let e := (liftAlgEquiv _).trans (equivOfEq (geometric_constants j y))
  let C := crossField k (fun i => j (y i) ^ 2)
  letI : IsAlgClosed (fiberBase k (j ∘ y)) := (algebraicClosure.isAlgClosure C Ω).isAlgClosed
  exact IsAlgClosed.of_ringEquiv _ _ e.symm.toRingEquiv

end Septic
