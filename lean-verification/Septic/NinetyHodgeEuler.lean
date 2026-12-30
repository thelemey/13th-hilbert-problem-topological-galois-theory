import Septic.NinetyHodgeRealize

/-! Записка 52. §4. Степень −9, характеристика 1 и сечение для представления ранга десять. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

open IntermediateField
open scoped IntermediateField

variable {M : Type} [Field M] [Algebra k M] [IsAlgClosed k] [CharZero k] [CharZero M]
    {l : k} {t : M} {z : Label → M}

theorem euler (m₀ : Model l t z) (B : Layers l t) :
    ∃ (ρ : (M ≃ₐ[k⟮t⟯] M) →* Matrix Row Row k) (d : Row → ℤ) (A : Matrix Row Row M),
      Profile B (descended ρ) 4 14 27 ∧ Minimal B (descended ρ) d A ∧
      -(∑ i, d i) = -9 ∧ (Fintype.card Row : ℤ) - ∑ i, d i = 1 ∧
      ∃ x ∈ B.sections, x ≠ 0 := by
  obtain ⟨ρ,hρ⟩ := Realizes.profile m₀ half_realizes B
  obtain ⟨_,_,F⟩ := representation_frame ρ m₀.properties.1 m₀.trans B
  have hn : Fintype.card Row = 10 := Fintype.card_fin 10
  obtain ⟨d,A,j,hm,hj⟩ := F.positive_euler m₀ (uniform_action ρ) hρ (by rw [hn]; decide)
  have he := hm.formula m₀ (uniform_action ρ) hρ
  rw [hn] at he
  refine ⟨ρ,d,A,hρ,hm,?_,?_,hm.1.section hj⟩
  · omega
  rw [hn]
  omega

end Hodge

end Septic.Ninety
