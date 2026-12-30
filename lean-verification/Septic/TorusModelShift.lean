import Septic.TorusFunctions

/-! Записка 57. §3. Явное действие группы знаков на алгебре-модели над полем определения. -/
namespace Septic.Torus
open Finset Module
open scoped Classical TensorProduct
variable {B C Ω : Type} [Field B] [Field C] [Field Ω] [Algebra B C] [Algebra B Ω]
    [Algebra C Ω] [IsScalarTower B C Ω] {ι : Type} [Fintype ι] {n : ℕ}
variable {y w : Fin n → Ω}

theorem shifted_mem (b : Bits n) {f : Bits n → Ω} (hf : f ∈ model B w) :
    (fun i => f (i + b)) ∈ model B w := by
  unfold model at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨j,rfl⟩ := h
    have hh : (fun i => coordinate w j (i+b)) =
        if b j = 0 then coordinate w j else -coordinate w j := by
      funext i
      rw [coordinate,Pi.add_apply,add_comm,signed_add]
      split
      · rename_i h
        simp [signed,coordinate,h]
      rename_i h
      simp [signed,coordinate,h]
    rw [hh]
    split
    · exact coordinate_mem B w j
    exact neg_mem (coordinate_mem B w j)
  | algebraMap a => exact (model B w).algebraMap_mem a
  | add a c _ _ ha hc => exact add_mem ha hc
  | mul a c _ _ ha hc => exact mul_mem ha hc

noncomputable def modelShift (B : Type) [Field B] [Algebra B Ω] (w : Fin n → Ω) (b : Bits n) :
    model B w ≃ₐ[B] model B w where
  toFun f := ⟨_,shifted_mem b f.property⟩
  invFun f := ⟨_,shifted_mem (-b) f.property⟩
  left_inv f := Subtype.ext (funext fun i =>
    show f.val (i+ -b+b) = f.val i by rw [← sub_eq_add_neg,sub_add_cancel])
  right_inv f := Subtype.ext (funext fun i =>
    show f.val (i+b+ -b) = f.val i by rw [add_assoc,add_neg_cancel,add_zero])
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def modelAction (B : Type) [Field B] [Algebra B Ω] (w : Fin n → Ω) :
    Signs n →* (model B w ≃ₐ[B] model B w) where
  toFun b := modelShift B w b.toAdd
  map_one' := by
    apply AlgEquiv.ext
    intro f
    exact Subtype.ext (funext fun i => show f.val (i+0) = f.val i by rw [add_zero])
  map_mul' b c := by
    apply AlgEquiv.ext
    intro f
    exact Subtype.ext (funext fun i =>
      show f.val (i+(b.toAdd+c.toAdd)) = f.val (i+b.toAdd+c.toAdd) by rw [add_assoc])

theorem model_action (b : Signs n) (a : model B w) (i : Bits n) :
    (modelAction B w b a).val i = a.val (i+b.toAdd) := rfl

end Septic.Torus
