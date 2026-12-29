import Septic.NinetyChosen
import Septic.NinetyLabelDescent

/-! Записка 52. Заданное λ и заданное отождествление группы сохраняются одновременно. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k B P : Type} [Field k] [Field B] [Field P] [Algebra k B] [Algebra B P]
    [Algebra k P] [IsScalarTower k B P] {α : A7 ≃* (P ≃ₐ[B] P)}

def Prescribed (Ω : Type) [Field Ω] [Algebra P Ω] (l : k) (α : A7 ≃* (P ≃ₐ[B] P)) : Prop :=
    ∃ (N : Type) (_ : Field N) (_ : Algebra P N) (_ : Algebra B N)
      (_ : IsScalarTower B P N) (_ : Algebra k N) (_ : IsScalarTower k B N)
      (_ : IsScalarTower k P N) (_ : FiniteDimensional P N) (j : N →ₐ[P] Ω)
      (R : IntermediateField B N) (θ : A7 ≃* (N ≃ₐ[R] N))
      (w : Label → N) (s : labelField k w),
      finrank B R = 90 ∧ MeetInBase B P R N ∧
      adjoin R (Set.range (algebraMap P N)) = ⊤ ∧
      (∀ g a, θ g (algebraMap P N a) = algebraMap P N (α g a)) ∧
      (∀ g i, θ g (w i) = w (g • i)) ∧ Model l s (labelIn k w) ∧
      Function.Injective j

theorem prescribed (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra P Ω]
    [IsGalois B P] [IsAlgClosed k] [CharZero k] [Algebra ℚ k]
    (α : A7 ≃* (P ≃ₐ[B] P)) (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    {l : k} (hl : Parameter l) (hf : (⊤ : IntermediateField k P).FG) : Prescribed Ω l α := by
  letI : CharZero P := charZero_of_injective_algebraMap (algebraMap k P).injective
  let τ : A7 →* (P ≃ₐ[k] P) := {
    toFun g := (α g).restrictScalars k
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }
  have hi : Function.Injective τ := fun _ _ he =>
    α.injective (AlgEquiv.ext (fun a => DFunLike.congr_fun he a))
  obtain ⟨N,y,w,h⟩ := chosen_section hk hl hf hi
  obtain ⟨R,θ,hd,hn,hm,hg,_,hθ,hw⟩ := h.descent α (fun _ _ => rfl)
  obtain ⟨s,_,m⟩ := h.curve
  letI : FiniteDimensional P N := finite_of_finrank_pos (by rw [hn]; decide)
  letI : IsScalarTower k B N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k P N, IsScalarTower.algebraMap_apply B P N,
      ← IsScalarTower.algebraMap_apply k B P]
  let j : N →ₐ[P] Ω := IsAlgClosed.lift
  exact ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,j,R,θ,w,s,hd,hm,hg,hθ,hw,m,j.injective⟩

end Septic.Ninety
