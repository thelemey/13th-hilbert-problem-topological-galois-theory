import Septic.CostModel

/-! Записка 60. §3. Правые сдвиги меток задают регулярное действие на модели над меньшим полем. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ}
    {E : IntermediateField k P}
variable (e : A ≃* Cycles m) (χ : ∀ i, RootCharacter k (m i)) {y w : Fin n → P}
variable (D : Type) [Field D] [Algebra D P] [Algebra k D] [IsScalarTower k D P]

theorem shift_mem (a : A) {f : A → P} (hf : f ∈ smallModel e χ D w) :
    (fun b => f (b*a)) ∈ smallModel e χ D w := by
  let R := smallModel e χ D w
  unfold smallModel at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    let c := (χ i).val (e a i).toAdd
    have hh : (fun b => axisValue e χ w i (b*a)) =
        algebraMap D (A → P) (algebraMap k D c) * axisValue e χ w i := by
      funext b
      change factorValue e χ i (b*a) * w i =
        algebraMap D P (algebraMap k D c) * (factorValue e χ i b * w i)
      rw [← IsScalarTower.algebraMap_apply k D P,factor_mul,mul_comm (factorValue (P:=P) e χ i b) (factorValue e χ i a),mul_assoc]
      rfl
    rw [hh]
    exact R.mul_mem (R.algebraMap_mem _) (axisIn _ _ _ _ _)
  | algebraMap a => exact R.algebraMap_mem a
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

noncomputable def translate (w : Fin n → P) (a : A) :
    smallModel e χ D w ≃ₐ[D] smallModel e χ D w where
  toFun f := ⟨_,shift_mem e χ D a f.property⟩
  invFun f := ⟨_,shift_mem e χ D a⁻¹ f.property⟩
  left_inv f := Subtype.ext (funext fun b =>
    show f.val (b*a⁻¹*a) = f.val b by rw [inv_mul_cancel_right])
  right_inv f := Subtype.ext (funext fun b =>
    show f.val (b*a*a⁻¹) = f.val b by rw [mul_inv_cancel_right])
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def translations (w : Fin n → P) :
    A →* (smallModel e χ D w ≃ₐ[D] smallModel e χ D w) where
  toFun a := translate e χ D w a
  map_one' := by
    apply AlgEquiv.ext
    intro f
    exact Subtype.ext (funext fun i => show f.val (i*1) = f.val i by rw [mul_one])
  map_mul' a b := by
    apply AlgEquiv.ext
    intro f
    exact Subtype.ext (funext fun i =>
      show f.val (i*(a*b)) = f.val (i*a*b) by rw [mul_assoc])

end Septic.Cost
