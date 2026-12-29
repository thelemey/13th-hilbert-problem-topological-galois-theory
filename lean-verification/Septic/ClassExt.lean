import Septic.MovingClass

/-! Записка 49, §7. Гомоморфизм группы классов определяется значениями на разностях общих мест. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}
    {o w : Place F M} {S : Finset (Place F M)} {n : ℕ}
    [IsAlgClosed F] [CharZero M]

open Filter

theorem pic_ext (h : CurveField F M) {A : Type} [AddCommGroup A]
    {f g : Pic0 F M →+ A} {P : Place F M → Prop}
    (hp : ∀ᶠ w in cofinite, P w)
    (he : ∀ a b, P a → P b → f (pairClass a b) = g (pairClass a b)) : f = g := by
  apply AddMonoidHom.ext
  intro z
  have ht := eventually_cofinite.mp hp
  obtain ⟨Z,hZ,hz⟩ := move_class h z ht.toFinset
  rw [← hZ]
  by_cases h₀ : Z = 0
  · rw [h₀,map_zero,map_zero,map_zero]
  have hw : ∃ w : Place F M, Z.val w.val ≠ 0 := by
    by_contra! h'
    apply h₀
    apply Subtype.ext
    funext v
    by_contra hn
    exact hn (h' ⟨v,valid Z hn⟩)
  have hg (w : Place F M) (hw : Z.val w.val ≠ 0) : P w := by
    by_contra hn
    exact hw (hz w (ht.mem_toFinset.mpr hn))
  obtain ⟨w,hw⟩ := hw
  obtain ⟨ι,hi,a,ha⟩ := span_pairs Z w
  letI := hi
  rw [ha]
  simp only [map_sum,map_zsmul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hn : Z.val (a i).val = 0
  · rw [hn,zero_smul,zero_smul]
  exact congrArg (Z.val (a i).val • ·) (he _ _ (hg _ hn) (hg _ hw))

theorem eventual_unit (h : CurveField F M) (hx : x ≠ 0) :
    ∀ᶠ w : Place F M in cofinite, w.val x = 1 := by
  obtain ⟨S,hS,_⟩ := curve_product h.fg h.trdeg x
  have hs : {w : Place F M | w.val ∈ S}.Finite :=
    S.finite_toSet.preimage Subtype.val_injective.injOn
  filter_upwards [hs.eventually_cofinite_notMem] with w hw
  exact val_one_of_order hx (not_ne_iff.mp (fun hn => hw ((hS _).mpr ⟨w.property,hn⟩)))

end Septic.Pic
