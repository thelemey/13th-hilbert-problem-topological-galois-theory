import Septic.HasseDescendTest
import Septic.SepticGroup

/-! Записка 55. §7. Оба утверждения (1) для каждого промежуточного поля, поднимающегося в большее неподвижное поле. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {k Ω M R : Type} [Field k] [Field Ω] [Field M] [Field R] [Algebra k Ω]
    [Algebra R M] {x : Label → Ω} {y : Label → M} {a b c : Ω}
    {E : IntermediateField k Ω} (j : M →+* Ω) (π : A7 ≃* (M ≃ₐ[R] M))
    (hπ : ∀ g i, π g (y i) = y (g • i)) (hy : ∀ i, j (y i) = x i)
    (hE : ∀ u ∈ E, ∃ d : R, j (algebraMap R M d) = u)

def Conclusion (a b c : Ω) (x : Label → Ω) (E : IntermediateField k Ω) (l : Ω) : Prop :=
  E ⊓ (septicField k a b c x).restrictScalars k = orientedBase k a b c x ∧
    ∀ (i : Label) (w : Ω), w ∈ E⟮x i⟯ → Ninety.f l w ∈ E → w ∈ E

variable [CharZero Ω] [IsAlgClosed Ω] (hx : RootLabels a b c x)
    (he : orientedBase k a b c x ≤ E)
include hπ hy hE hx he

theorem descend_intersection :
    E ⊓ (septicField k a b c x).restrictScalars k = orientedBase k a b c x := by
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  refine le_antisymm ?_ (le_inf he (fun w hw => L.algebraMap_mem (⟨w,hw⟩ : K)))
  intro w hw
  obtain ⟨_,_,_,hr⟩ := over_coeff hx (coeff_le_oriented k a b c x)
  obtain ⟨d,hd⟩ := descend_labels j π hπ hy (fun u : K => hE _ (he u.property))
    hr ⟨⟨_,delta_mem k a b c x⟩,rfl⟩ (u:=w) hw.2 (hE w hw.1)
  exact hd ▸ d.property

theorem descend_conclusion {l : M} (ht : OneRootTest R y l) :
    Conclusion a b c x E (j l) := by
  refine ⟨descend_intersection j π hπ hy hE hx he,fun i w hw hf => ?_⟩
  obtain ⟨_,_,_,hr⟩ := over_coeff hx ((coeff_le_oriented k a b c x).trans he)
  obtain ⟨d,hd⟩ := descend_test j π hπ hy (fun u : E => hE _ u.property)
    hr ⟨⟨_,he (delta_mem k a b c x)⟩,rfl⟩ ht i w hw ⟨⟨_,hf⟩,rfl⟩
  exact hd ▸ d.property

end Septic.HasseWitt
