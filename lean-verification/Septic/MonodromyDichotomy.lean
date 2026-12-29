import Septic.MonodromyRegularBase
import Septic.MonodromyConstants

/-! Записка 53. §10. Дихотомия для алгебраических констант при сохранении группы после шага. -/
namespace Septic.Monodromy
open IntermediateField Module
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {M P A B : IntermediateField k X} {ρ : A7 →* (X ≃ₐ[k] X)}

variable (hm : ∀ g, ∀ x ∈ M, ρ g x ∈ M)
    (ha : A ≤ M ⊓ below ρ ⊤)
    (hr : relativeBase (M ⊓ below ρ ⊤) A = A)
    (hb : A ≤ B) (hf : B ≤ below ρ ⊤)

include ha hr

theorem fixed_constants :
    relativeBase M A ⊓ below ρ ⊤ = A := by
  apply le_antisymm
  · intro x hx
    have hh : x ∈ relativeBase (M ⊓ below ρ ⊤) A := ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
    rwa [hr] at hh
  · exact le_inf (le_inf (ha.trans inf_le_left) (le_hull A)) (ha.trans inf_le_right)

def ConstantsCover (ρ : A7 →* (X ≃ₐ[k] X)) (P A : IntermediateField k X) : Prop :=
  ∃ (Q : IntermediateField k P) (π : A7 ≃* (P ≃ₐ[Q] P)),
       IsGalois Q P ∧ Q.map P.val = A ∧ finrank Q P = 2520 ∧
       ∀ g (x : P), (π g x).val = ρ g x.val

include hm hb hf

theorem constants_dichotomy :
    let E := M ⊓ below ρ ⊤
    let P := relativeBase M A
    P ⊓ below ρ ⊤ = A ∧ P ⊓ B = A ∧ Algebra.trdeg k P = Algebra.trdeg k A ∧
    relativeBase M P = P ∧
    (P = A ∨ (M = E ⊔ P ∧
      ConstantsCover ρ P A)) := by
  intro E P
  have he : P ⊓ below ρ ⊤ = A := fixed_constants ha hr
  have ha' : A ≤ M := ha.trans inf_le_left
  have hp : A ≤ P := le_inf ha' (le_hull A)
  have he' : P ⊓ B = A := le_antisymm ((inf_le_inf_left P hf).trans he.le) (le_inf hp hb)
  refine ⟨he,he',same_dimension hp inf_le_right,base_regular ha',?_⟩
  have hs : ∀ g, ∀ x ∈ P, ρ g x ∈ P := by
    intro g x hx
    have hg : g ∈ fixes ρ A := (le_below ρ).mp (ha.trans inf_le_right)
      (show g ∈ (⊤ : Subgroup A7) from trivial)
    exact ⟨hm g x hx.1,fixes_preserves ρ hg x hx.2⟩
  rcases fixed_or_faithful hs with h|h
  · exact Or.inl ((inf_eq_left.mpr h).symm.trans he)
  · obtain ⟨Q,π,hg,heq,hd,hπ⟩ := faithful_constants hs h
    exact Or.inr ⟨generated_by_faithful hs hm inf_le_left h,Q,π,hg,heq.trans he,hd,hπ⟩

end Septic.Monodromy
