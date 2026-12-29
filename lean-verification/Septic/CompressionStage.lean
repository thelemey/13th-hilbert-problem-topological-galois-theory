import Septic.TraceFieldChain

/-! Записка 50. Конечная ступень, над которой подполе кривой несёт полную группу. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable {L : IntermediateField K M} {F₀ F₁ : IntermediateField k M}

structure Compression (L : IntermediateField K M) (E D : IntermediateField k M) : Prop where
  base : K ≤ E
  degree : 0 < extensionDegree K E
  full : E ⊓ L.restrictScalars k = K
  curve : CurveField k D
  inside : D ≤ E ⊔ L.restrictScalars k
  group : SevenOver E D

theorem finite_coordinates [Algebra.IsAlgebraic K M] {ι : Type} [Finite ι] (u : ι → M) :
    0 < extensionDegree K (coordinates K u) := by
  let R := Set.range (fun ij : ι × ι => u ij.1/u ij.2)
  letI : Finite R := (Set.finite_range _).to_subtype
  letI : Module.Finite K (adjoin K R) := finiteDimensional_adjoin (S := R)
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  have he : coordinates K u = (adjoin K R).restrictScalars k := by
    rw [restrictScalars_adjoin_eq_sup]
    rfl
  rw [he,degree_restrict]
  exact Module.finrank_pos

theorem FieldDescent.compressions (h : FieldDescent L E D F₁ F₀)
    (hc : CurveField k D) (hf : 0 < extensionDegree K F₁) :
    let F := F₁ ⊓ (L.restrictScalars k ⊔ D)
    Compression L F₁ D ∧ Compression L F D ∧
      ∃ n ∈ Icc 1 3, extensionDegree K F₁ = extensionDegree K F * n := by
  intro F
  have hb : K ≤ F := le_sup_left.trans h.chain.middle
  have ha : F ≤ F₁ := inf_le_left
  have he := degree_mul hb ha
  have hp := Nat.pos_of_mul_pos_right (he.symm ▸ hf : 0 < extensionDegree K F * extensionDegree F F₁)
  have hq := Nat.pos_of_mul_pos_left (he.symm ▸ hf : 0 < extensionDegree K F * extensionDegree F F₁)
  refine ⟨⟨h.chain.base,hf,h.chain.full,hc,h.chain.inside.trans_eq (sup_comm _ _),h.group⟩,
    ⟨hb,by omega,?_,hc,le_sup_right.trans_eq h.chain.composite_eq.symm,?_⟩,
    extensionDegree F F₁,mem_Icc.mpr ⟨by omega,h.chain.cubic⟩,he.symm⟩
  · exact smaller_inter h.chain.full hb ha
  have hj : F ⊓ D = F₁ ⊓ D :=
    le_antisymm (inf_le_inf_right _ ha) (le_inf (le_inf inf_le_left
      (inf_le_right.trans le_sup_right)) inf_le_right)
  have lift (J : IntermediateField k M) (hJ : J ≤ D) (he' : J = F₁ ⊓ D) :
      let V := extendScalars hJ
      IsGalois J V ∧ Nonempty (A7 ≃* (V ≃ₐ[J] V)) := by
    subst J
    exact h.group
  exact lift _ inf_le_right hj

end Septic.Descent
