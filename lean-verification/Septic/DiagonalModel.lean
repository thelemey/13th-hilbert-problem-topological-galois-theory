import Septic.DiagonalField
import Septic.TensorAction

/-! Записка 42, §4. Построение поля R диагонали. Один элемент
второго сомножителя даёт алгебраическую константу вне R. -/
namespace Septic
open Module IntermediateField
open scoped TensorProduct

variable {C E M D T G : Type} [Field C] [Field E] [Field M] [Field D] [Field T]
    [Group G] [Algebra C E] [Algebra C M] [Algebra C D] [Algebra C T]
    [Algebra E M] [Algebra E T] [Algebra M T]
    [IsScalarTower C E M] [IsScalarTower C M T] [IsScalarTower E M T]

theorem diagonal_model [Nontrivial G] [IsGalois E M] [FiniteDimensional E M]
    [FiniteDimensional C D] (e : M ⊗[C] D ≃ₐ[M] T)
    (α : G ≃* (M ≃ₐ[E] M)) (β : G →* (D ≃ₐ[C] D)) (hb : Function.Injective β) :
    ∃ R : IntermediateField E T, finrank E R = finrank C D ∧
      MeetInBase E M R T ∧ adjoin R (Set.range (algebraMap M T)) = ⊤ ∧
      IsGalois R T ∧ Nonempty (G ≃* (T ≃ₐ[R] T)) ∧ ∃ z : T, z ∉ R ∧ IsAlgebraic C z := by
  letI : FiniteDimensional M T := finite_of_finrank_pos (by rw [tensor_degree e]; exact finrank_pos)
  letI := FiniteDimensional.trans E M T
  obtain ⟨γ,hγ⟩ := tensor_action e α.toMonoidHom β
  have hh (g : G) (a : M) : γ g (algebraMap M T a) = algebraMap M T (α g a) := by
    have hu := hγ g a 1
    rw [map_one] at hu
    exact (congrArg (γ g) (e.commutes a).symm).trans (hu.trans (e.commutes (α g a)))
  obtain ⟨π,_⟩ := diagonal_action α γ hh
  refine ⟨fixedField γ.range,(diagonal_degree α γ hh).trans (tensor_degree e),
    diagonal_meet α γ hh,diagonal_generate α γ hh,galois_fixed _,⟨π⟩,?_⟩
  let j := (e.restrictScalars C).toAlgHom.comp
    (Algebra.TensorProduct.includeRight : D →ₐ[C] M ⊗[C] D)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  have he : ∃ b : D, β g b ≠ b := by
    by_contra! h
    exact hg (hb ((show β g = 1 from AlgEquiv.ext h).trans (map_one β).symm))
  obtain ⟨b,hb⟩ := he
  refine ⟨j b,?_,(Algebra.IsAlgebraic.isAlgebraic (R := C) b).algHom j⟩
  intro h
  have hs := (mem_fixedField_iff _ _).mp h (γ g) ⟨g,rfl⟩
  have hu := hγ g 1 b
  rw [map_one] at hu
  exact hb (j.injective (hu.symm.trans hs))

theorem restrict_constants {K : Type} [Field K] [Algebra C K] [Algebra K D]
    [IsScalarTower C K D] (β : G ≃* (D ≃ₐ[K] D)) :
    ∃ t : G →* (D ≃ₐ[C] D), Function.Injective t ∧ ∀ g z, t g z = β g z := by
  let t : G →* (D ≃ₐ[C] D) := {
    toFun := fun g => (β g).restrictScalars C
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h => by rw [map_mul]; rfl }
  exact ⟨t,fun _ _ he => β.injective (AlgEquiv.ext fun z => DFunLike.congr_fun he z),
    fun _ _ => rfl⟩

end Septic
