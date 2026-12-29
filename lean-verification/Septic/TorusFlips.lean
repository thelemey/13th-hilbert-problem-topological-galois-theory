import Septic.TorusSigns
import Septic.RootMotion

/-! Записка 57. §2. Независимые смены знаков на поле радикалов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

abbrev generated (k : Type) [Field k] [Algebra k Ω] (y : Fin n → Ω) :=
  adjoin k (Set.range y)

def inside (k : Type) [Field k] [Algebra k Ω] (y : Fin n → Ω) (i : Fin n) : generated k y :=
  ⟨y i,subset_adjoin k _ (Set.mem_range_self i)⟩

theorem signed_mem {E : IntermediateField k Ω} (b : ZMod 2) {z : Ω} :
    signed b z ∈ E ↔ z ∈ E := by unfold signed;split <;> simp

theorem generated_twist (k : Type) [Field k] [Algebra k Ω] (y : Fin n → Ω) (e : Bits n) :
    generated k (twist e y) = generated k y := by
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · rintro _ ⟨i,rfl⟩
    exact (signed_mem _).mpr (subset_adjoin k _ (Set.mem_range_self i))
  rintro _ ⟨i,rfl⟩
  exact (signed_mem (e i)).mp (subset_adjoin k _ (Set.mem_range_self i))

theorem move_generators (hi : AlgebraicIndependent k x) (hj : AlgebraicIndependent k y)
    (he : generated k y = generated k x) :
    ∃ σ : generated k x ≃ₐ[k] generated k x, ∀ i, (σ (inside k x i)).val = y i := by
  let e := hi.aevalEquivField.symm.trans hj.aevalEquivField
  refine ⟨e.trans (IntermediateField.equivOfEq he),fun i => ?_⟩
  let p := MvPolynomial.X (R:=k) i
  let w := algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p
  have ha : hi.aevalEquivField w = inside k x i := Subtype.ext
    ((hi.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _))
  have hb : (hj.aevalEquivField w).val = y i :=
    (hj.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _)
  change (e (inside k x i)).val = _
  rw [← ha,show e (hi.aevalEquivField w) = hj.aevalEquivField w by simp [e],hb]

variable [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

include hi hy

theorem flips (e : Bits n) :
    ∃ σ : generated k y ≃ₐ[k] generated k y, ∀ i, σ (inside k y i) = signed (e i) (inside k y i) := by
  have he (i) : twist e y i ^ 2 = x i := (twist_sq _ _ _).trans (hy i)
  obtain ⟨σ,hσ⟩ := move_generators (radical_independent hi hy)
    (radical_independent hi he) (generated_twist k y e)
  exact ⟨σ,fun i => Subtype.ext (by
    rw [hσ]
    exact (signed_map (generated k y).val.toRingHom (e i) (inside k y i)).symm)⟩

theorem flips_top (ht : generated k y = ⊤) (e : Bits n) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ i, σ (y i) = signed (e i) (y i) := by
  obtain ⟨σ,hσ⟩ := flips hi hy e
  let f := (IntermediateField.equivOfEq ht).trans (IntermediateField.topEquiv : (⊤ : IntermediateField k Ω) ≃ₐ[k] Ω)
  refine ⟨f.symm.trans (σ.trans f),fun i => ?_⟩
  have ht' : f.symm (y i) = inside k y i := f.injective (f.apply_symm_apply _)
  rw [AlgEquiv.trans_apply,AlgEquiv.trans_apply,ht',hσ]
  exact signed_map f.toRingEquiv.toRingHom _ _

end Septic.Torus
