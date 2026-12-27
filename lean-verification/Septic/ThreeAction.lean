import Septic.SolvableThree
import Septic.PencilDescent

/-! Записка 47. Если сопряжения переставляют три различных
элемента, группа поля, ими порождённого, вкладывается в S₃. -/
namespace Septic.Diagram
open IntermediateField
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {z : Row Ω}

theorem three_action [Normal E Ω] (hz : Function.Injective z)
    (hp : ∀ σ : Ω ≃ₐ[E] Ω, ∃ e : Equiv.Perm (Fin 3), ∀ i, σ (z i) = z (e i)) :
    let B := adjoin E (Set.range z)
    Nat.card (B ≃ₐ[E] B) ≤ 6 ∧ IsSolvable (B ≃ₐ[E] B) := by
  intro B
  let y (i) : B := ⟨z i,subset_adjoin E _ (Set.mem_range_self i)⟩
  have hi : Function.Injective y := fun _ _ he => hz (congrArg B.val he)
  have he (σ : B ≃ₐ[E] B) : ∃ e : Equiv.Perm (Fin 3), ∀ i, σ (y i) = y (e i) := by
    obtain ⟨e,he⟩ := hp (σ.liftNormal Ω)
    exact ⟨e,fun i => Subtype.ext (((σ.liftNormal_commutes Ω (y i)).symm).trans (he i))⟩
  choose e heq using he
  let f : (B ≃ₐ[E] B) →* Equiv.Perm (Fin 3) :=
    { toFun := e
      map_one' := by
        apply Equiv.ext
        intro i
        exact hi (heq 1 i).symm
      map_mul' := by
        intro a b
        apply Equiv.ext
        intro i
        apply hi
        exact (heq (a*b) i).symm.trans ((congrArg a (heq b i)).trans (heq a _)) }
  apply order_three f
  intro a b hab
  have h : a.toAlgHom = b.toAlgHom := by
    apply adjoin_algHom_ext E
    rintro u ⟨i,rfl⟩
    change a (y i) = b (y i)
    change e a = e b at hab
    rw [heq,heq,hab]
  exact AlgEquiv.ext fun u => DFunLike.congr_fun h u

end Septic.Diagram
