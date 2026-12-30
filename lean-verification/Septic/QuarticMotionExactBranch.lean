import Septic.QuarticMotionSelectBranch
import Septic.QuarticMotionComparablePlaces

/-! Записка 62. §9. Реализация любого продолжения через выбранную ветвь. -/
namespace Septic.QuarticMotion
open Polynomial IntermediateField
open scoped Classical
variable {L M N : Type} [Field L] [Field M] [Field N] [Algebra L M] [Algebra L N]
    {V : ValuationSubring M} {W : ValuationSubring N} {x : M}
open HasseWitt Finset
variable {k : Type} [Field k] [Infinite k] [Algebra k (Resid W)] [FiniteDimensional L M]

theorem SameBase.exact_branch (h : SameBase L V W) (hs : AllBranches L M N)
    (hl : BaseLifts L k W) :
    ∃ φ : M →ₐ[L] N, V = W.comap φ.toRingHom := by
  obtain ⟨φ,hφ⟩ := h.select hs hl
  have hc : SameBase L V (W.comap φ.toRingHom) := by
    intro c
    change algebraMap L M c ∈ V ↔ φ (algebraMap L M c) ∈ W
    rw [AlgHom.commutes,h c]
  refine ⟨φ,hc.equal_of_le ?_⟩
  intro a ha
  change φ a ∈ W at ha
  by_contra hn
  have hz : a ≠ 0 := by
    intro he
    exact hn (he.symm ▸ V.zero_mem)
  have he : Reduces V a⁻¹ 0 := by
    by_contra he
    obtain ⟨_,u,hu,_⟩ := inverse_integral he
    rw [inv_inv] at hu
    exact hn (hu ▸ u.property)
  have hm : Reduces W (φ a) (IsLocalRing.residue W ⟨_,ha⟩) := ⟨⟨_,ha⟩,rfl,rfl⟩
  have hh := hm.mul (hφ _ he)
  rw [← map_mul,mul_inv_cancel₀ hz,map_one,mul_zero] at hh
  exact zero_ne_one (hh.unique (Reduces.one W))

end Septic.QuarticMotion
