import Septic.TorusDirectMove
import Septic.RegularTensor

/-! Записка 60. §2. Любая конечная модель тензорного произведения даёт шаг, содержащий исходное поле. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}

open scoped TensorProduct

def HasModel (C : Type) [Field C] (P : Type) [Field P] [Algebra C P]
    (E : IntermediateField k Ω) [Algebra C E] (d : ℕ) : Prop :=
  ∃ D : IntermediateField k E, Algebra.trdeg k D ≤ d ∧
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra D R) (_ : Module.Finite D R),
      Nonempty (E ⊗[D] R ≃ₐ[E] E ⊗[C] P)

variable {C P : Type} [Field C] [Field P] [Algebra C P] [Algebra C E]
    [Algebra C Ω] [IsScalarTower C E Ω] [CharZero Ω]

theorem HasModel.move (h : HasModel C P E d) (j : P →ₐ[C] Ω) (z : P) :
    ∃ F, Move E F d ∧ j z ∈ F := by
  obtain ⟨D,ht,R,_,_,_,⟨e⟩⟩ := h
  let f := (tensorEval E j).comp e.toAlgHom
  obtain ⟨S,hs,ha,hm⟩ := tensor_values (fun _ : Unit => f) (e.symm (1 ⊗ₜ[C] z))
  obtain ⟨F,hF,hg⟩ := finite_move D ht hs ha
  have he := hg _ (hm ())
  simp only [f,AlgHom.comp_apply,AlgEquiv.coe_algHom,AlgEquiv.apply_symm_apply,
    tensorEval_tmul,map_one,one_mul] at he
  exact ⟨F,hF,he⟩

theorem HasModel.route [FiniteDimensional C P] [CharZero C] (h : HasModel C P E d)
    (j : P →ₐ[C] Ω) : ∃ F, Route E F [d] ∧ ∀ z, j z ∈ F := by
  obtain ⟨b,hb⟩ := Field.exists_primitive_element C P
  obtain ⟨F,hm,hf⟩ := h.move j b
  refine ⟨F,.cons hm (.nil _),fun z => ?_⟩
  have hz : z ∈ C⟮b⟯ := by rw [hb];trivial
  induction hz using adjoin_induction with
  | mem a ha => rw [Set.mem_singleton_iff.mp ha];exact hf
  | algebraMap a =>
    rw [j.commutes,IsScalarTower.algebraMap_apply C E Ω]
    exact hm.le (algebraMap C E a).property
  | add a b _ _ ha hb => rw [map_add];exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul];exact mul_mem ha hb
  | inv a _ ha => rw [map_inv₀];exact inv_mem ha

end Septic.Cost
