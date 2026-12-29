import Septic.DegreeZero
import Septic.OrderNorm

/-! Записка 49, §7. Прямой образ мест и их конечные слои. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {S T : Finset (Valuation M ℤᵐ⁰)} {f : Valuation M ℤᵐ⁰ → ℤ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K] [IsScalarTower F M K]
    {w : Valuation K ℤᵐ⁰}

structure Cover (F M K : Type) [Field F] [Field M] [Field K]
    [Algebra F M] [Algebra F K] [Algebra M K] where
  lower : Valuation K ℤᵐ⁰ → Valuation M ℤᵐ⁰
  fiber : Valuation M ℤᵐ⁰ → Finset (Valuation K ℤᵐ⁰)
  under : ∀ w, CurvePlace F w → CurvePlace F (lower w) ∧ AbovePlace (lower w) w
  above : ∀ v, CurvePlace F v → ∀ w, w ∈ fiber v ↔ CurvePlace F w ∧ AbovePlace v w
  total : ∀ v, CurvePlace F v → ∑ w ∈ fiber v, ramIndex v w = (finrank M K:ℤ)

theorem cover_exists [CharZero M] [CharZero K] [IsAlgClosed F]
    (h : CurveField F M) (hK : CurveField F K) : Nonempty (Cover F M K) := by
  let j := IsScalarTower.toAlgHom F M K
  choose! p hp hu using fun w hw => h.restrict_place hK j (w := w) hw
  choose! q hq he using fun v hv => h.fiber_indices hK (v := v) hv
  exact ⟨p,q,fun w hw => ⟨hp w hw,hu w hw⟩,hq,he⟩

namespace Cover
variable (c : Cover F M K)

omit [IsScalarTower F M K] in
theorem lies_over (hw : CurvePlace F w) : w ∈ c.fiber (c.lower w) :=
  (c.above _ (c.under w hw).1 _).mpr ⟨hw,(c.under w hw).2⟩

omit [IsScalarTower F M K] in
theorem lower_eq (hv : CurvePlace F v) (hw : w ∈ c.fiber v) : c.lower w = v := by
  obtain ⟨hw',ha⟩ := (c.above _ hv _).mp hw
  obtain ⟨hu,hh⟩ := c.under w hw'
  exact hh.unique hu hv ha

omit [IsScalarTower F M K] in
theorem valid_union (hs : ∀ v ∈ S, CurvePlace F v) (hw : w ∈ S.biUnion c.fiber) :
    CurvePlace F w := by
  obtain ⟨v,hv,hh⟩ := mem_biUnion.mp hw
  exact ((c.above _ (hs _ hv) _).mp hh).1

omit [IsScalarTower F M K] in
theorem disjoint (hs : ∀ v ∈ S, CurvePlace F v) :
    Set.PairwiseDisjoint (S : Set (Valuation M ℤᵐ⁰)) c.fiber := by
  intro v hv u hu he
  exact disjoint_left.mpr fun _ hv' hu' =>
    he ((c.lower_eq (hs _ hv) hv').symm.trans (c.lower_eq (hs _ hu) hu'))

end Cover

end Septic.Pic
