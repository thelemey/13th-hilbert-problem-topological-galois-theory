import Septic.PointValue

/-! Записка 49, §7. Групповой закон для отображений групп классов, заданных на общих местах. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
open Filter
variable {W : WeierstrassCurve F} {r z m : M} {c d s : F}
variable {P Q : Points W M} {f g : Pic0 F M →+ W.toAffine.Point}

def Represents (P : Points W M) (f : Pic0 F M →+ W.toAffine.Point) : Prop :=
  ∃ R : Place F M → W.toAffine.Point, (∀ᶠ w in cofinite, At w P (R w)) ∧
    ∀ a b, f (pairClass a b) = R a - R b

namespace Represents

theorem zero : Represents (0 : Points W M) 0 :=
  ⟨fun _ => 0,Eventually.of_forall (fun _ => trivial),fun _ _ => (sub_self _).symm⟩

theorem neg (hf : Represents P f) : Represents (-P) (-f) := by
  obtain ⟨R,hr,he⟩ := hf
  refine ⟨fun w => -R w,hr.mono (fun _ hh => hh.neg),?_⟩
  intro a b
  rw [AddMonoidHom.neg_apply,he]
  rw [neg_sub,neg_sub_neg]

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem add (hf : Represents P f) (hg : Represents Q g) : Represents (P+Q) (f+g) := by
  obtain ⟨R,hr,he⟩ := hf
  obtain ⟨S,hs,hh⟩ := hg
  refine ⟨fun w => R w + S w,?_,?_⟩
  · filter_upwards [hr,hs,At.general_add h P Q] with w h₁ h₂ h₃
    exact h₃ _ _ h₁ h₂
  intro a b
  rw [AddMonoidHom.add_apply,he,hh]
  exact sub_add_sub_comm _ _ _ _

theorem unique (hf : Represents P f) (hg : Represents P g) : f = g := by
  obtain ⟨R,hr,he⟩ := hf
  obtain ⟨S,hs,hh⟩ := hg
  have ht : ∀ᶠ w in cofinite, R w = S w := by
    filter_upwards [hr,hs] with w h₁ h₂
    exact h₁.unique h₂
  apply pic_ext h ht
  intro a b ha hb
  rw [he,hh,ha,hb]

end Represents

end Septic.Pic
