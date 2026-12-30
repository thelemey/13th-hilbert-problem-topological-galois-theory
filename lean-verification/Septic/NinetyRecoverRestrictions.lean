import Septic.NinetyRecoverOrbit
import Septic.NinetySectionTransport

/-! Записка 52. §8. Конечность множества ограничений на конечно порождённое поле без условия вложения K в это поле. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [Algebra P Ω] [IsScalarTower k P Ω] {K : IntermediateField k Ω}

noncomputable def conjugateMap (K : IntermediateField k Ω) (P : Type) [Field P]
    [Algebra k P] [Algebra P Ω] [IsScalarTower k P Ω] (η : Ω ≃ₐ[K] Ω) : P →ₐ[k] Ω :=
  (η.restrictScalars k).toAlgHom.comp (IsScalarTower.toAlgHom k P Ω)

theorem finite_restrictions [Algebra.IsAlgebraic K Ω] (hf : (⊤ : IntermediateField k P).FG) :
    (Set.range (conjugateMap K P)).Finite := by
  obtain ⟨S,hs,he⟩ := fg_def.mp hf
  letI : Finite S := hs.to_subtype
  let V (a : S) := Set.range fun σ : Ω ≃ₐ[K] Ω => σ (algebraMap P Ω a.val)
  letI (a : S) : Finite (V a) := (finite_conjugates (K:=K) _).to_subtype
  let f : Set.range (conjugateMap K P) → ∀ a : S, V a :=
    fun p a => ⟨p.val a,by
      obtain ⟨σ,hσ⟩ := p.property
      exact ⟨σ,DFunLike.congr_fun hσ a.val⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    refine generated_fixed x.val.toRingHom y.val.toRingHom he
      (fun z => (x.val.commutes z).trans (y.val.commutes z).symm) ?_ a
    intro z hz
    exact congrArg Subtype.val (congrFun h (⟨z,hz⟩ : S))
  letI := Finite.of_injective f hi
  exact Set.toFinite _

end Septic.Ninety
