import Septic.QuarticMotionBoundedBranches
import Septic.HasseResidueAvoid

/-! Записка 62. §9. Выбор одного вложения, сохраняющего все нулевые вычеты. -/
namespace Septic.QuarticMotion
open Polynomial IntermediateField
open scoped Classical
variable {L M N : Type} [Field L] [Field M] [Field N] [Algebra L M] [Algebra L N]
    {V : ValuationSubring M} {W : ValuationSubring N} {x : M}
open HasseWitt Finset
variable {k : Type} [Field k] [Infinite k] [Algebra k (Resid W)] [FiniteDimensional L M]

theorem SameBase.one_small (h : SameBase L V W) (hs : AllBranches L M N)
    (hx : Reduces V x 0) : ∃ φ : M →ₐ[L] N, Reduces W (φ x) 0 := by
  by_cases hn : x = 0
  · obtain ⟨φ⟩ := nonempty_algHom_of_splits
      (fun z : M => ⟨Algebra.IsIntegral.isIntegral (R:=L) z,hs z⟩)
    exact ⟨φ,by rw [hn,map_zero]; exact Reduces.zero W⟩
  by_contra! hφ
  have hc : x⁻¹ ∈ V := by
    apply h.bounded hs
    intro φ
    rw [map_inv₀]
    obtain ⟨_,u,hu,_⟩ := inverse_integral (hφ φ)
    exact hu ▸ u.property
  have he : Reduces V x⁻¹ (IsLocalRing.residue V ⟨_,hc⟩) := ⟨⟨_,hc⟩,rfl,rfl⟩
  have hh := hx.mul he
  rw [mul_inv_cancel₀ hn,zero_mul] at hh
  exact one_ne_zero ((Reduces.one V).unique hh)

theorem SameBase.collect_small (h : SameBase L V W) (hl : BaseLifts L k W)
    (S : Finset M) : ∃ z, Reduces V z 0 ∧ ∀ φ : M →ₐ[L] N, Reduces W (φ z) 0 →
      ∀ a ∈ S, Reduces V a 0 → Reduces W (φ a) 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,Reduces.zero V,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨y,hy,hi⟩ := ih
    by_cases ha : Reduces V a 0
    · let T := {φ : M →ₐ[L] N | ¬ (Reduces W (φ a) 0 ∧ Reduces W (φ y) 0)}
      obtain ⟨c,_,⟨u,hu,_⟩,hd⟩ := hl.avoid (fun φ : T => φ.val a) (fun φ => φ.val y)
        (fun φ => φ.property)
      have hm := (h c).mpr (hu ▸ u.property)
      have hc : Reduces V (algebraMap L M c) (IsLocalRing.residue V ⟨_,hm⟩) :=
        ⟨⟨_,hm⟩,rfl,rfl⟩
      refine ⟨a + algebraMap L M c * y,by simpa using ha.add (hc.mul hy),fun φ he b hb hh => ?_⟩
      have hp : Reduces W (φ a) 0 ∧ Reduces W (φ y) 0 := by
        by_contra hn
        rw [map_add,map_mul,AlgHom.commutes] at he
        exact hd ⟨φ,hn⟩ he
      rcases mem_insert.mp hb with rfl|hb
      · exact hp.1
      exact hi φ hp.2 b hb hh
    refine ⟨y,hy,fun φ he b hb hh => ?_⟩
    rcases mem_insert.mp hb with rfl|hb
    · exact (ha hh).elim
    exact hi φ he b hb hh

theorem SameBase.select (h : SameBase L V W) (hs : AllBranches L M N) (hl : BaseLifts L k W) :
    ∃ φ : M →ₐ[L] N, ∀ z, Reduces V z 0 → Reduces W (φ z) 0 := by
  by_contra! hn
  choose z hz he using hn
  obtain ⟨a,ha,hh⟩ := h.collect_small hl (univ.image z)
  obtain ⟨φ,hφ⟩ := h.one_small hs ha
  exact he φ (hh φ hφ _ (mem_image_of_mem z (mem_univ φ)) (hz φ))

end Septic.QuarticMotion
