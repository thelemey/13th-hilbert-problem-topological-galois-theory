import Septic.AffineCenter

/-! Записка 49, §7. Функция простого порядка в одном месте, обратимая в остальных отмеченных местах. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}
    {o w : Place F M} {S : Finset (Place F M)} {n : ℕ}
    [IsAlgClosed F] [CharZero M]

omit [CharZero M] in
theorem avoid_values (h : CurveField F M) (S : Finset (Place F M))
    (hx : SinglePole F o.val n x) (hn : 0 < n) :
    ∃ y : M, SinglePole F o.val n y ∧
      ∀ w ∈ S, w ≠ o → placeOrder w.val y = 0 := by
  have hh (w : Place F M) (hw : w ≠ o) : ∃ a : F, w.val (x-algebraMap F M a) < 1 :=
    h.residue w.property (hx.2.2 _ w.property (fun he => hw (Subtype.ext he)))
  choose! a ha using hh
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (S.image a)
  have hy := shift_pole hx hn b
  refine ⟨_,hy,?_⟩
  intro w hw he
  have hu : w.val (x-algebraMap F M b) ≤ 1 :=
    hy.2.2 _ w.property (fun h => he (Subtype.ext h))
  apply order_of_unit
  exact hu.antisymm (le_of_not_gt (fun hl =>
    hb (mem_image.mpr ⟨w,hw,residue_unique (ha w he) hl⟩)))

theorem large_poles (h : CurveField F M) (w : Place F M) :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, ∃ y, SinglePole F w.val m y := by
  obtain ⟨T,_,ht⟩ := h.gap_bound w.property
  refine ⟨T.sup id + 1,by omega,?_⟩
  intro m hm
  apply not_gap
  intro hg
  have he : m ≤ T.sup id := le_sup (f := id) (ht _ hg)
  omega

theorem prescribed_one (h : CurveField F M) (w : Place F M) (S : Finset (Place F M)) :
    ∃ y : M, y ≠ 0 ∧ ∀ v ∈ S, placeOrder v.val y = atom w v.val := by
  obtain ⟨n,hn,hu⟩ := large_poles h w
  obtain ⟨_,hr⟩ := hu n le_rfl
  obtain ⟨_,hs⟩ := hu (n+1) (by omega)
  obtain ⟨r,hr',hr₀⟩ := avoid_values h S hr hn
  obtain ⟨s,hs',hs₀⟩ := avoid_values h S hs (by omega)
  refine ⟨r/s,div_ne_zero hr'.1 hs'.1,?_⟩
  intro v hv
  rw [order_div _ hr'.1 hs'.1,atom]
  split
  · rename_i he
    rw [he,hr'.2.1,hs'.2.1]
    omega
  rename_i hne
  have hv' : v ≠ w := fun he => hne (congrArg Subtype.val he)
  rw [hr₀ v hv hv',hs₀ v hv hv',sub_self]

end Septic.Pic
