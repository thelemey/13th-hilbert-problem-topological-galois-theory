import Septic.TensorAction

/-! Записка 42, §§3–4. Тензорная модель MD в заданном общем поле.
Формула произведения определяет ограничение действия на весь композит. -/
namespace Septic
open IntermediateField
open scoped TensorProduct

variable {C M D P : Type} [Field C] [Field M] [Field D] [Field P]
    [Algebra C M] [Algebra C D] [Algebra C P] [Algebra M P] [IsScalarTower C M P]

theorem tensor_inside [CharZero C] [Algebra.IsAlgebraic C D]
    (hc : algebraicClosure C M = ⊥) (j : D →ₐ[C] P) :
    ∃ (T : IntermediateField M P) (e : M ⊗[C] D ≃ₐ[M] T),
      T = adjoin M (Set.range j) ∧
      ∀ a b, (e (a ⊗ₜ[C] b) : P) = algebraMap M P a * j b := by
  classical
  letI : Field (M ⊗[C] D) := (regular_tensor_field hc D).toField
  let v := tensorEval M j
  let W := adjoin M (Set.range j)
  refine ⟨v.fieldRange,AlgEquiv.ofInjectiveField v,?_,fun _ _ => rfl⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change v x ∈ W
    induction x with
    | zero => rw [map_zero]; exact W.zero_mem
    | tmul a b => exact W.mul_mem (W.algebraMap_mem _) (subset_adjoin M _ (Set.mem_range_self b))
    | add a b ha hb => rw [map_add]; exact W.add_mem ha hb
  · apply adjoin_le_iff.mpr
    rintro _ ⟨b,rfl⟩
    refine ⟨1 ⊗ₜ[C] b,?_⟩
    change algebraMap M P 1 * j b = j b
    rw [map_one,one_mul]

variable {E F : Type} [Field E] [Field F] [Algebra E M] [Algebra E P]
    [IsScalarTower E M P] [Algebra F P]

omit [IsScalarTower C M P] in
theorem tensor_restriction (T : IntermediateField M P) (j : D →ₐ[C] P)
    (e : M ⊗[C] D ≃ₐ[M] T) (he : ∀ a b, (e (a ⊗ₜ[C] b) : P) = algebraMap M P a * j b)
    (α : M ≃ₐ[E] M) (β : D ≃ₐ[C] D) (γ : T ≃ₐ[E] T) (σ : P ≃ₐ[F] P)
    (ha : ∀ a, algebraMap M P (α a) = σ (algebraMap M P a))
    (hb : ∀ b, j (β b) = σ (j b))
    (hg : ∀ a b, γ (e (a ⊗ₜ[C] b)) = e (α a ⊗ₜ[C] β b)) (z : T) :
    T.val (γ z) = σ (T.val z) := by
  obtain ⟨x,rfl⟩ := e.surjective z
  induction x with
  | zero => simp
  | tmul a b =>
    change (γ (e (a ⊗ₜ[C] b)) : P) = σ (e (a ⊗ₜ[C] b))
    rw [hg,he,he,ha,hb,map_mul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,map_add,hx,hy]

end Septic
