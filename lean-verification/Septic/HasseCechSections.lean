import Septic.HasseCechQuotient
import Septic.HasseSectionFrobenius

/-! Записка 55. §§3–4. Лорановские коэффициенты как все инвариантные сечения над пересечением двух карт. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Cech
open Wedges
open Pic Ninety IntermediateField Polynomial
open scoped LaurentPolynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17] [IsAlgClosed k]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))

def OnOverlap (x : Exterior M four) :=
  Symmetric σ x ∧ ∀ w : Place k M, w.val t = 1 → IntegralAt w.val x

def OnLeft (x : Exterior M four) :=
  Symmetric σ x ∧ ∀ w : Place k M, w.val t ≤ 1 → IntegralAt w.val x

def OnRight (x : Exterior M four) :=
  Symmetric σ x ∧ ∀ w : Place k M, 1 ≤ w.val t → IntegralAt w.val x

noncomputable def sections (p : Chains k four) : Exterior M four :=
  (powerCoordinates m.roots.inj four).symm (fun I => realize m.trans (p I))

omit [CharP k 17] [IsAlgClosed k] in
theorem section_coeff (p : Chains k four) (I : Parts four) :
    coefficient z I (sections m p) = realize m.trans (p I) :=
  congrFun ((powerCoordinates m.roots.inj four).apply_symm_apply
    (fun J => realize m.trans (p J))) I

omit [CharP k 17] [IsAlgClosed k] in
theorem sections_inj : Function.Injective (sections (four:=four) m) := by
  intro p q he
  funext I
  apply realize_injective m.trans
  rw [← section_coeff m p I,← section_coeff m q I,he]

include m hσ

theorem on_overlap_iff (x : Exterior M four) :
    OnOverlap σ x ↔ ∀ I, Overlap k t (coefficient z I x) := by
  constructor
  · intro hx I
    have hr := (symmetric_iff m σ hσ x).mp hx.1
    exact ⟨hr I,fun w hw => (finite_power_basis m hw.le hr).mp (hx.2 w hw) I⟩
  intro hx
  have hr : Descended k t z x := fun I => (hx I).1
  exact ⟨(symmetric_iff m σ hσ x).mpr hr,fun w hw =>
    (finite_power_basis m hw.le hr).mpr (fun I => (hx I).2 w hw)⟩

theorem sections_overlap (p : Chains k four) : OnOverlap σ (sections m p) := by
  rw [on_overlap_iff m σ hσ]
  intro I
  rw [section_coeff]
  exact on_overlap m.trans (p I)

theorem overlap_sections (hx : OnOverlap σ x) : ∃! p, sections m p = x := by
  choose p hp using fun I => overlap_expansion m.trans m.properties.1
    ((on_overlap_iff m σ hσ x).mp hx I)
  have he : sections m p = x := by
    apply (powerCoordinates m.roots.inj four).injective
    funext I
    exact (section_coeff m p I).trans (hp I)
  exact ⟨p,he,fun q hq => sections_inj m (hq.trans he.symm)⟩


end Cech

end Septic.HasseWitt
