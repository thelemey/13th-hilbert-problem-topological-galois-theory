import Septic.PicardFactor
import Septic.GapDual
import Septic.CubicGaps

/-! Записка 49, §7. Отображение Абеля на местах и отсутствие простого полюса при положительном роде. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}

abbrev Place (F M : Type) [Field F] [Field M] [Algebra F M] :=
  {v : Valuation M ℤᵐ⁰ // CurvePlace F v}

noncomputable def atom (a : Place F M) (v : Valuation M ℤᵐ⁰) : ℤ :=
  if v = a.val then 1 else 0

noncomputable def pairDiv (a b : Place F M) : Div0 F M :=
  ⟨fun v => atom a v - atom b v,by
    refine ⟨{a.val,b.val},⟨?_,?_⟩,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact a.property
      rw [mem_singleton.mp h]
      exact b.property
    · intro v hv
      by_contra hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      exact hv (by simp [atom,hn.1,hn.2])
    rw [sum_sub_distrib]
    simp [atom]⟩

noncomputable def pairClass (a b : Place F M) : Pic0 F M :=
  QuotientAddGroup.mk' (principal F M) (pairDiv a b)

theorem pairClass_self (a : Place F M) : pairClass a a = 0 := by
  have he : pairDiv a a = 0 := Subtype.ext (funext fun _ => sub_self _)
  rw [pairClass,he,map_zero]

theorem pairClass_add (a b c : Place F M) :
    pairClass a b + pairClass b c = pairClass a c := by
  have he : pairDiv a b + pairDiv b c = pairDiv a c :=
    Subtype.ext (funext fun _ => sub_add_sub_cancel _ _ _)
  rw [pairClass,pairClass,← map_add,he,pairClass]

theorem no_simple_pole [IsAlgClosed F] [CharZero M] (h : CurveField F M)
    (hg : 0 < gapGenus F M) (hv : CurvePlace F v) : ¬ SinglePole F v 1 x := by
  intro hp
  have he : {i | IsGap F v i} = (∅ : Set ℕ) := by
    apply Set.eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hn,hh⟩ := hn
    have hu := hp.raise hp (n-1)
    rw [one_mul,show 1+(n-1) = n by omega] at hu
    exact hh ⟨_,hu⟩
  rw [h.genus_eq hv,he,Set.ncard_empty] at hg
  exact lt_irrefl _ hg

theorem pairClass_ne [IsAlgClosed F] [CharZero M] (h : CurveField F M)
    (hg : 0 < gapGenus F M) {a b : Place F M} (hn : a ≠ b) : pairClass a b ≠ 0 := by
  intro he
  obtain ⟨x,hx,hx'⟩ := (QuotientAddGroup.eq_zero_iff (pairDiv a b)).mp he
  apply no_simple_pole h hg b.property (x := x)
  refine ⟨hx,?_,?_⟩
  · rw [← hx' _ b.property]
    change atom a b.val - atom b b.val = _
    simp [atom,show b.val ≠ a.val from fun he => hn (Subtype.ext he.symm)]
  intro v hv hv'
  by_contra! hlt
  have ho := order_of_pole v hlt
  rw [← hx' v hv] at ho
  change atom a v - atom b v < 0 at ho
  simp [atom,hv'] at ho
  split at ho <;> omega

end Septic.Pic
