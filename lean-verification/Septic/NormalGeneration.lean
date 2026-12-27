import Septic.NormalDescent
import Mathlib.FieldTheory.Normal.Closure

/-! Записка 42, §§3–4. Если P порождено над F алгебраическими
над C элементами, регулярное над C подрасширение M с группой A₇
содержится в нормальном замыкании F/E. -/
namespace Septic
open IntermediateField

variable {C E F M P Ω : Type} [Field C] [Field E] [Field F] [Field M] [Field P] [Field Ω]
    [Algebra C E] [Algebra C P] [Algebra C Ω] [Algebra E F] [Algebra E P]
    [Algebra E Ω] [Algebra F P] [Algebra P Ω] [IsScalarTower E F P] [IsScalarTower E P Ω]
    [IsScalarTower C P Ω]

theorem normal_generation (E : Type) [Field E] [Algebra E F] [Algebra E P] [Algebra E Ω]
    [IsScalarTower E F P] [IsScalarTower E P Ω] (S : Set P)
    (hs : ∀ z ∈ S, IsAlgebraic C z) (hg : adjoin F S = ⊤) (x : P) :
    algebraMap P Ω x ∈ adjoin (normalClosure E F Ω) (algebraicClosure C Ω : Set Ω) := by
  let N := normalClosure E F Ω
  let V := adjoin N (algebraicClosure C Ω : Set Ω)
  have hx : x ∈ adjoin F S := by rw [hg]; trivial
  refine adjoin_induction F (p := fun y _ => algebraMap P Ω y ∈ V) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact subset_adjoin N _ (mem_algebraicClosure_iff.mpr
      ((hs y hy).algHom (IsScalarTower.toAlgHom C P Ω)))
  · intro y
    let j := (IsScalarTower.toAlgHom E P Ω).comp (IsScalarTower.toAlgHom E F P)
    exact V.algebraMap_mem ⟨j y,j.fieldRange_le_normalClosure ⟨y,rfl⟩⟩
  · intro a b _ _ ha hb
    rw [map_add]
    exact V.add_mem ha hb
  · intro a _ ha
    rw [map_inv₀]
    exact V.inv_mem ha
  · intro a b _ _ ha hb
    rw [map_mul]
    exact V.mul_mem ha hb

variable [Algebra C M] [Algebra E M] [Algebra M P] [Algebra M Ω]
    [IsScalarTower C E M] [IsScalarTower C E Ω] [IsScalarTower C M Ω]
    [IsScalarTower M P Ω] [IsScalarTower E M Ω] [IsGalois E Ω] [CharZero C] [Normal E M]

theorem normal_contains (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hc : algebraicClosure C M = ⊥) (S : Set P)
    (hs : ∀ z ∈ S, IsAlgebraic C z) (hg : adjoin F S = ⊤) :
    ∀ x : M, algebraMap M Ω x ∈ normalClosure E F Ω := by
  apply normal_descent _ hc (fun _ => centerless_A7 ρ)
  intro x
  rw [IsScalarTower.algebraMap_apply M P Ω]
  exact normal_generation E S hs hg _

end Septic
