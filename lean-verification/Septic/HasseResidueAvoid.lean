import Septic.HasseGaussField

/-! Записка 55. §6. Два разных остаточных наклона не могут занулить одну и ту же ненулевую пару, даже если у её компонент есть полюсы. -/
namespace Septic.HasseWitt
open IsLocalRing
variable {A k Ω : Type} [Field A] [Field k] [Field Ω] [Algebra A Ω]
    {V : ValuationSubring Ω} [Algebra k (Resid V)]

theorem inverse_integral {x : Ω} (h : ¬ Reduces V x 0) : ∃ t, Reduces V x⁻¹ t := by
  rcases V.mem_or_inv_mem x with hm|hm
  · let z : V := ⟨x,hm⟩
    have hz : Reduces V x (residue V z) := ⟨z,rfl,rfl⟩
    have hn : residue V z ≠ 0 := fun he => h (he ▸ hz)
    exact ⟨_,hz.inv hn⟩
  exact ⟨_,⟨x⁻¹,hm⟩,rfl,rfl⟩

theorem two_slopes {x y a b : Ω} {r s : Resid V}
    (ha : Reduces V a r) (hb : Reduces V b s) (hn : r ≠ s)
    (hu : Reduces V (x+a*y) 0) (hv : Reduces V (x+b*y) 0) :
    Reduces V x 0 ∧ Reduces V y 0 := by
  have hh := hu.sub hv
  rw [add_sub_add_left_eq_sub,← sub_mul,sub_zero] at hh
  have hy := hh.div (ha.sub hb) (sub_ne_zero.mpr hn)
  rw [mul_div_cancel_left₀ _ ((ha.sub hb).ne_zero (sub_ne_zero.mpr hn)),zero_div] at hy
  have hx := hu.sub (ha.mul hy)
  rw [add_sub_cancel_right,mul_zero,sub_zero] at hx
  exact ⟨hx,hy⟩

theorem BaseLifts.avoid [Infinite k] (h : BaseLifts A k V) {ι : Type} [Finite ι]
    (x y : ι → Ω) (hn : ∀ i, ¬ (Reduces V (x i) 0 ∧ Reduces V (y i) 0)) :
    ∃ (a : A) (r : k), Reduces V (algebraMap A Ω a) (algebraMap k (Resid V) r) ∧
      ∀ i, ¬ Reduces V (x i + algebraMap A Ω a * y i) 0 := by
  choose d hd using h
  let S (i : ι) := {r : k | Reduces V (x i + algebraMap A Ω (d r) * y i) 0}
  have hs (i : ι) : (S i).Subsingleton := by
    intro r hr s hs
    by_contra he
    exact hn i (two_slopes (hd r) (hd s) ((algebraMap k (Resid V)).injective.ne he) hr hs)
  have ht := Set.finite_iUnion (fun i => (hs i).finite)
  obtain ⟨r,hr⟩ := ht.infinite_compl.nonempty
  exact ⟨d r,r,hd r,fun i hi => hr (Set.mem_iUnion.mpr ⟨i,hi⟩)⟩

end Septic.HasseWitt
