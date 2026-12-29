import Septic.NinetyTensorField
import Septic.TensorAction

/-! Записка 52. Точная степень композита и спуск степени рациональной функции по алгебраическому расширению констант. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField

theorem tensor_full {A B T N : Type} [Field A] [Field B] [Field T] [Field N]
    [Algebra A T] [Algebra A B] [Algebra A N] [Algebra B N] [IsScalarTower A B N]
    (j : T →ₐ[A] N) (gen : adjoin B (Set.range j) = ⊤)
    (ht : IsField (B ⊗[A] T)) : finrank B N = finrank A T := by
  letI : Field (B ⊗[A] T) := ht.toField
  let φ := tensorEval B j
  have hh : adjoin B (Set.range j) ≤ φ.fieldRange := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨(1:B) ⊗ₜ[A] x,?_⟩
    change algebraMap B N 1 * j x = j x
    rw [map_one,one_mul]
  rw [gen] at hh
  have hs : Function.Surjective φ := fun x => hh (show x ∈ (⊤ : IntermediateField B N) from trivial)
  exact tensor_degree (AlgEquiv.ofBijective φ ⟨φ.injective,hs⟩)

theorem tower_degree_exact {P K A B T N : Type}
    [Field P] [Field K] [Field A] [Field B] [Field T] [Field N]
    [Algebra P K] [Algebra.IsAlgebraic P K] [Algebra P A] [Algebra A T] [Algebra P T]
    [IsScalarTower P A T] [Algebra A B] [Algebra P B] [IsScalarTower P A B]
    [Algebra A N] [Algebra B N] [IsScalarTower A B N]
    (ht : IsField (K ⊗[P] T))
    (f : K →ₐ[P] B) (g : T →ₐ[A] N) (hg : adjoin B (Set.range g) = ⊤)
    (hf : adjoin A (Set.range f) = ⊤) : finrank B N = finrank A T :=
  tensor_full g hg (enlarge_tensor f hf ht)

theorem generate_constant {A K N : Type} [Field A] [Field K] [Field N]
    [Algebra K N] (B : IntermediateField K N) [Algebra A B]
    (D : IntermediateField A B) (hd : ∀ a : K, algebraMap K B a ∈ D)
    (hz : ∀ S : IntermediateField K N,
      (∀ a : A, (algebraMap A B a).val ∈ S) → B ≤ S) : D = ⊤ := by
  let S : IntermediateField K N := {
    carrier := {x | ∃ b : B, b ∈ D ∧ b.val = x}
    mul_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x*y,D.mul_mem hx hy,rfl⟩
    add_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x+y,D.add_mem hx hy,rfl⟩
    inv_mem' := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x⁻¹,D.inv_mem hx,rfl⟩
    algebraMap_mem' := fun r => ⟨_,hd r,rfl⟩ }
  have he := hz S (fun a => ⟨_,D.algebraMap_mem a,rfl⟩)
  apply top_le_iff.mp
  intro u _
  obtain ⟨a,ha,he⟩ := he u.property
  exact (show a = u from Subtype.ext he) ▸ ha


end Septic.Ninety
