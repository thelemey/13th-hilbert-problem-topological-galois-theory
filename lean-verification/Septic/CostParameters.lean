import Septic.CostKummer

/-! Записка 60. §3. Явные параметры Куммера после перехода к неподвижному полю первых сомножителей. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ} [∀ i, NeZero (m i)]
    {E : IntermediateField k P}
variable {e : A ≃* Cycles m} {χ : ∀ i, RootCharacter k (m i)} {y w : Fin n → P}

def initialGroup (e : A ≃* Cycles m) (d : ℕ) :=
  ((dropCycles m (first n d)).comp e.toMonoidHom).ker

variable (h : Eigen e χ τ y)
include h

omit [∀ i, NeZero (m i)] in
theorem Eigen.power_fixed (i : Fin n) : y i ^ m i ∈ fixedField τ.range := by
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨a,rfl⟩
  rw [map_pow,h.2,mul_pow,factor_pow,one_mul]

omit [∀ i, NeZero (m i)] in
theorem Eigen.tail_fixed {i : Fin n} (hi : i ∉ first n d) :
    y i ∈ fixedField ((initialGroup e d).map τ) := by
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨a,ha,rfl⟩
  have hh : dropCycles m (first n d) (e a) = 1 := ha
  have he : e a i = 1 := congrFun hh ⟨i,mem_compl.mpr hi⟩
  rw [h.2,factorValue,he,show (1:Multiplicative (ZMod (m i))).toAdd = 0 from rfl,
    (χ i).zero,map_one,one_mul]

omit [∀ i, NeZero (m i)] in
theorem Eigen.parameters (d : ℕ) :
    let E := fixedField ((initialGroup e d).map τ)
    ∃ (D : IntermediateField k E) (c : Fin n → E) (w : Fin n → P),
      Algebra.trdeg k D ≤ d ∧ (∀ i, ∃ a : D, w i ^ m i = algebraMap D P a) ∧
      (∀ i, w i ≠ 0) ∧ ∀ i, algebraMap E P (c i) * y i = w i := by
  intro E
  let S := first n d
  let z (i : S) : E := ⟨y i ^ m i,field_le τ _ (h.power_fixed i)⟩
  let D := adjoin k (Set.range z)
  let c (i) : E := if hi : i ∈ S then 1 else ⟨(y i)⁻¹,inv_mem (h.tail_fixed hi)⟩
  let w (i) := if i ∈ S then y i else (1:P)
  refine ⟨D,c,w,?_,?_,?_,?_⟩
  · have hh := trdeg_generators k z
    rw [Cardinal.mk_fintype,Fintype.card_coe,first_size] at hh
    exact hh.trans (by exact_mod_cast min_le_right n d)
  · intro i
    by_cases hi : i ∈ S
    · let j : S := ⟨i,hi⟩
      refine ⟨⟨z j,subset_adjoin k _ (Set.mem_range_self j)⟩,?_⟩
      rw [show w i = y i from if_pos hi]
      rfl
    exact ⟨1,by simp [w,hi]⟩
  · intro i
    unfold w
    split
    · exact h.1 i
    exact one_ne_zero
  intro i
  by_cases hi : i ∈ S
  · simp [c,w,hi]
  rw [show w i = 1 from if_neg hi,show algebraMap E P (c i) = (y i)⁻¹ by
    unfold c;rw [dif_neg hi];rfl,inv_mul_cancel₀ (h.1 i)]

end Septic.Cost
