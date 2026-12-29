import Septic.NinetyDominance
import Septic.NinetyGenus
import Septic.PairedAction

/-! Записка 52. Перенос модели с семью метками в произвольное надполе с теми же константами. -/
namespace Septic.Ninety
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω N : Type} [Field k] [Field Ω] [Field N] [Algebra k N] [Algebra k Ω]
    {l : k} {w : Label → N} {s : labelField k w} {x : Label → Ω} {E : IntermediateField k Ω}

theorem image_model [IsAlgClosed k] (j : N →ₐ[k] Ω)
    (m : Model l s (labelIn k w)) (ha : PairedAction E x (j ∘ w)) :
    Function.Injective (j ∘ w) ∧ ∃ t : labelField k (j ∘ w),
      Model l t (labelIn k (j ∘ w)) := by
  have hw : Function.Injective w := fun a b he => m.inj (Subtype.ext he)
  have hz := j.injective.comp hw
  refine ⟨hz,?_⟩
  have he (i : Label) : f (algebraMap k Ω l) ((j ∘ w) i) = j s.val := by
    rw [Function.comp_apply,← j.commutes]
    exact (map_f j.toRingHom _ _).symm.trans (congrArg j (congrArg Subtype.val (root m.eqn i)))
  have hh (g : A7) : ∃ ν : Ω ≃ₐ[k] Ω, ∀ i, ν ((j ∘ w) i) = (j ∘ w) (g • i) := by
    obtain ⟨σ,_,hσ⟩ := ha g
    exact ⟨σ.restrictScalars k,hσ⟩
  obtain ⟨t,_,ht⟩ := model_inside m.parameter hz he hh
  exact ⟨t,ht⟩

end Septic.Ninety
