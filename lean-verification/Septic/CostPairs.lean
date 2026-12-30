import Septic.CostInertia

/-! Записка 60. §2. Группа согласованных пар и сюръекция на исходную абелеву группу. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {k Ω P : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    {K E F : IntermediateField k Ω} {u : List ℕ}
    {n : ℕ} {x : Fin n → P} {j : P →ₐ[k] Ω} {τ : A →* (P ≃ₐ[k] P)}

def pairs (σ : G →* (Ω ≃ₐ[k] Ω)) (τ : A →* (P ≃ₐ[k] P)) (j : P →ₐ[k] Ω) :
    Subgroup (G × A) where
  carrier := {t | ∀ b, σ t.1 (j b) = j (τ t.2 b)}
  one_mem' := by
    intro b
    change σ 1 (j b) = j (τ 1 b)
    rw [map_one,map_one];rfl
  mul_mem' := by
    intro a b ha hb z
    change σ (a.1*b.1) (j z) = j (τ (a.2*b.2) z)
    rw [map_mul,map_mul,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hb z,ha _]
  inv_mem' := by
    intro a ha z
    change σ a.1⁻¹ (j z) = j (τ a.2⁻¹ z)
    apply (σ a.1).injective
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,ha _,
      ← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl

variable [CharZero k] [IsAlgClosed k]

theorem paired_indices [FiniteDimensional K Ω] [IsGalois K Ω]
    {V : ValuationSubring Ω} (hc : ConstantUnits k V)
    {I : Subgroup (Ω ≃ₐ[K] Ω)}
    (hi : Inertial V ((overBase K).comp I.subtype))
    (ht : Function.Injective τ) (hl : ∀ a : A, ∃ g : I, ∀ b, g.val (j b) = j (τ a b))
    (he : K ≤ E) (hr : Route E F u) (hf : ∀ s : Ω ≃ₐ[K] Ω, ∀ b, s (j b) ∈ F) :
    IndexSum A u.sum (extensionDegree K E) := by
  let σ := (overBase K).comp I.subtype
  let J := pairs σ τ j
  let f := (MonoidHom.fst I A).comp J.subtype
  let π := (MonoidHom.snd I A).comp J.subtype
  have hp : Function.Surjective π := by
    intro a
    obtain ⟨g,hg⟩ := hl a
    exact ⟨⟨(g,a),hg⟩,rfl⟩
  have ha : Inertial V (σ.comp f) := fun g => hi (f g)
  refine galois_indices hc ha π hp (AlgHom.id k Ω) (I.subtype.comp f) (fun _ _ => rfl) he hr ?_
  intro s g hg
  apply ht
  apply AlgEquiv.ext
  intro b
  apply j.injective
  have hh : σ (f g) (s (s.symm (j b))) = s (s.symm (j b)) := hg _ (hf s.symm b)
  rw [s.apply_symm_apply] at hh
  rw [map_one]
  exact ((show σ (f g) (j b) = j (τ (π g) b) from g.property b).symm.trans hh)

end Septic.Cost
