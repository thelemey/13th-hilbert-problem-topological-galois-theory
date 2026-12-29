import Septic.HasseCechSections

/-! Записка 55. §4. Границы вычислены через регулярность инвариантных сечений на обеих картах кривой. -/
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

omit [CharP k 17] [IsAlgClosed k] in
theorem sections_add (p q : Chains k four) : sections m (p+q) = sections m p + sections m q := by
  apply (powerCoordinates m.roots.inj four).injective
  funext I
  change coefficient z I _ = coefficient z I _
  rw [map_add,section_coeff,section_coeff,section_coeff,Pi.add_apply,map_add]

include m hσ

theorem on_left_iff (p : Chains k four) :
    OnLeft σ (sections m p) ↔ ∀ I, Lower (p I) := by
  have hr := (sections_overlap m σ hσ p).1
  have hd := (symmetric_iff m σ hσ _).mp hr
  constructor
  · intro hx I
    rw [lower_iff m.trans m.properties.1]
    intro w hw
    rw [← section_coeff m p I]
    exact (finite_power_basis m hw hd).mp (hx.2 w hw) I
  intro hp
  refine ⟨hr,fun w hw => (finite_power_basis m hw hd).mpr (fun I => ?_)⟩
  rw [section_coeff]
  exact lower_regular m.trans (hp I) hw

theorem on_right_iff (p : Chains k four) :
    OnRight σ (sections m p) ↔ ∀ I, Upper (partWeight I) (p I) := by
  have ho := sections_overlap m σ hσ p
  constructor
  · intro hx I
    rw [upper_iff m.trans m.properties.1]
    intro w hw
    rcases hw.eq_or_lt with he|hl
    · rw [map_mul,map_pow,← he,one_pow,one_mul]
      exact (on_overlap m.trans (p I)).2 w he.symm
    rw [← section_coeff m p I]
    exact (weight_transition m hl _).mp (hx.2 w hw) I
  intro hp
  refine ⟨ho.1,fun w hw => ?_⟩
  rcases hw.eq_or_lt with he|hl
  · exact ho.2 w he.symm
  apply (weight_transition m hl _).mpr
  intro I
  rw [section_coeff]
  exact upper_regular m.trans (hp I) hw

theorem exact_at_chains (p : Chains k four) :
    read k four p = 0 ↔
      ∃ y u : Exterior M four, OnLeft σ y ∧ OnRight σ u ∧ sections m p = y + u := by
  rw [read_zero]
  constructor
  · rintro ⟨l,u,rfl,hl,hu⟩
    exact ⟨_,_,(on_left_iff m σ hσ l).mpr hl,(on_right_iff m σ hσ u).mpr hu,sections_add m _ _⟩
  rintro ⟨y,u,hy,hu,h⟩
  obtain ⟨a,rfl,_⟩ := overlap_sections m σ hσ
    (show OnOverlap σ y from ⟨hy.1,fun w hw => hy.2 w hw.le⟩)
  obtain ⟨b,rfl,_⟩ := overlap_sections m σ hσ
    (show OnOverlap σ u from ⟨hu.1,fun w hw => hu.2 w hw.ge⟩)
  rw [← sections_add] at h
  exact ⟨a,b,sections_inj m h,(on_left_iff m σ hσ a).mp hy,(on_right_iff m σ hσ b).mp hu⟩


end Cech

end Septic.HasseWitt
