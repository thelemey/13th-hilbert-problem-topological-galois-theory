import Septic.CurveIndexWeightedFree
import Septic.CurveIndexPencilConstants

/-! Записка 04. §7. Пучок из двух усреднённых линейных форм на независимом произведении. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Module IntermediateField Ninety
open scoped Classical IntermediateField WithZero TensorProduct
variable {k M P K T : Type} [Field k] [Field M] [Field P] [Field K] [Field T]
    [Algebra k M] [Algebra k P] [Algebra P K] [Algebra k K] [IsScalarTower k P K]
    [Algebra k T] [Algebra P T] [IsScalarTower k P T]
variable {N : Type} [Field N] [Algebra k N] [Algebra K N] [Algebra P N]
    [IsScalarTower k K N] [IsScalarTower k P N] [IsScalarTower P K N]
    {j : ℕ} {s : M} {z : Label → M} {τ : A7 →* (P ≃ₐ[k] P)}

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed K] [CharZero K] [CharZero N]
    [Algebra.IsAlgebraic P K]

theorem PencilModel.descended_pair (m : PencilModel k j s z) (hτ : Function.Injective τ)
    (i : M →ₐ[k] T) (u : M →ₐ[k] N) (f : T →ₐ[P] N)
    (h : adjoin P (Set.range i) = ⊤) (gen : adjoin K (Set.range u) = ⊤)
    (he : ∀ x, f (i x) = u x) (hi : Function.Injective (tensorEval K u)) :
    ∃ r : T, Transcendental P r ∧ finrank P⟮r⟯ T = pencilDegree j ∧
      ∀ (g : A7) (γ : T ≃ₐ[k] T),
        (∀ a, γ (algebraMap P T a) = algebraMap P T (τ g a)) →
        (∀ l, γ (i (z l)) = i (z (g • l))) → γ r = r := by
  let x := lifted j (i ∘ z)
  have hx : f ∘ x = lifted j (u ∘ z) := by
    have hh := lift_image f.toRingHom j (i ∘ z)
    have hu : f.toRingHom ∘ (i ∘ z) = u ∘ z := funext (fun l => he (z l))
    rwa [hu] at hh
  have m' := m.extend_constants u hi gen
  obtain ⟨ρ,H,pr⟩ := m'.realization
  have hd : Price.Degree K H (pencilDegree j) := pr.degree
  have hp : 0 < pencilDegree j := by unfold pencilDegree;split <;> decide
  obtain ⟨a,b,_,ht,hb⟩ := weighted_degree pr.curve hτ hd hp
    ⟨pr.regular,pr.free⟩ pr.nonzero
  let r := weighted τ x b / weighted τ x a
  have hr : f r = weighted τ (lifted j (u ∘ z)) b / weighted τ (lifted j (u ∘ z)) a := by
    unfold r
    rw [map_div₀,weighted_map,weighted_map,hx]
  refine ⟨r,?_,?_,?_⟩
  · intro ha
    rw [← hr] at ht
    exact ht ((ha.algHom f).tower_top K)
  · rw [← compositum_degree i u f h gen he hi,hr]
    exact hb
  intro g γ hg hz
  have hh (l) : γ (x l) = x (g • l) := by
    unfold x lifted liftMark
    split <;> simp only [map_div₀,map_pow,map_add,map_one,Function.comp_apply,hz]
  unfold r
  rw [map_div₀,weighted_fixed g γ hg hh,weighted_fixed g γ hg hh]

end Septic.CurveIndex
