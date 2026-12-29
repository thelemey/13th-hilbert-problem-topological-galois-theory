import Septic.NinetyTraceZero
import Septic.Stage

/-! Записка 52. Реализация нуля в поле одного корня, со всеми семью вложениями и со следом. -/
namespace Septic.Ninety
open IntermediateField Module Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x t : Label → Ω}

theorem root_generates {B P : Type} [Field B] [Field P] [Algebra B P] (x : P) :
    B⟮rootAt B x⟯ = ⊤ := by
  apply lift_injective B⟮x⟯
  rw [lift_adjoin,lift_top,Set.image_singleton]
  rfl

theorem zero_at [Algebra.IsAlgebraic E Ω] [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L))
    (X : Label → L) (hp : PermutesSeven ρ X) (hx : ∀ i, (X i).val = x i)
    (hi : Function.Injective x) (hk : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    (ht : Algebra.trdeg k E = 3) (h : NormalSign E x t) : TraceZero E x t := by
  let T := stageField L E
  let Y := stageValue L E ∘ X
  letI := stage_galois L hk
  obtain ⟨π,hπ⟩ := stage_action ρ X hp hk hm
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E T
  have hy : Function.Injective Y := by
    intro i j he
    exact hi ((hx i).symm.trans ((congrArg T.val he).trans (hx j)))
  have hp' : PermutesSeven π Y := hπ
  obtain ⟨σ,hσ⟩ := slots_of_labels π hp' hy 0
  have hh : slots (extendSlots T.val σ) (rootAt E (Y 0)) = x :=
    funext fun i => (congrArg T.val (congrFun hσ i)).trans (hx i)
  exact zero_line ht _ (degree_seven π hp' hy 0) hh (root_generates (Y 0)) h

end Septic.Ninety
