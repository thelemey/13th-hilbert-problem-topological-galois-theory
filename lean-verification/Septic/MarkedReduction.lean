import Septic.MarkedGroups
import Septic.UnmarkedGenus

/-! Записка 46. Перенос результата из конечной карты.
Остаются только четыре или пять простых меток. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed (fiberBase k y)]

theorem BranchFiber.marked_reduction (h : BranchFiber y t p q s)
    (r : Realizes k y) (hi : Function.Injective y) (hc : CurveField (fiberBase k y) M)
    (ht : ∀ l, t l ∈ fiberBase k y) (hh : HasHamilton y)
    (hv : CurvePlace (fiberBase k y) v) (ho : 0 < diagonalOrder v p q)
    {i : Label} (hm : 0 < fiberMult v p (t i)) : RemainingGroup (fun j => y j^2) i := by
  let D := fiberBase k y
  obtain ⟨l,hl,z,hz⟩ := h.recenter (D := D) (v := v) (fun a ha => hv.2 ⟨a,ha⟩) ht
  have ht' : ∀ i, (recipAt l ∘ t) i ∈ D := fun i => D.inv_mem (D.sub_mem (ht i) hl)
  obtain ⟨x,hx,hx',hg⟩ := hh
  have hh' : HasHamilton (invRoots l z q y) :=
    ⟨x,hx,hx',hg.trans (inv_roots_projective (chart_ne hz.lq) hz.nz)⟩
  have hp := recip_projective hz.ht
  have he := hz.finite.marked_groups hv hc ht' ((h.free r hi).projective hp)
    (hz.diag.symm ▸ ho) hh' ((hz.mult i).symm ▸ hm)
  rcases he with he | he
  · exact (h.no_zero r hi i (he.pullback hp)).elim
  exact he.pullback (h.projective.symm.trans hp)

end Septic
