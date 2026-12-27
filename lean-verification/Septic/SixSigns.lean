import Septic.ZeroLabels
import Septic.MarkedMotion

/-! Записка 46. Исключение отмеченной точки с шестью одинаковыми
знаками, в том числе при кратном выборе полюса нормировки. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

variable {u : Label → Resid v.valuationSubring} {U r : Resid v.valuationSubring}
    {b : SignProfile} {i j : Label} {w : M} [CharZero M] [CharZero (Resid v.valuationSubring)]

variable {D : IntermediateField k M}

omit [CharZero (Resid v.valuationSubring)] in
theorem BranchFiber.no_zero (h : BranchFiber y t p q s) (r : Realizes k y)
    (hi : Function.Injective y) (i : Label) : ¬ HamiltonZero t i := by
  have hr : Realizes k (fun j => y j ^ 2) := by
    intro g
    obtain ⟨σ,hσ⟩ := r g
    exact ⟨σ,fun j => by rw [map_pow,hσ]⟩
  exact fun he => no_zero_label hr (square_injective r hi) i (he.pullback h.projective.symm)

omit [CharZero (Resid v.valuationSubring)] in
theorem SignLimit.six_signs [IsAlgClosed D] [CharZero D]
    (H : SignLimit v t (fiberVector y t q) p q s u U r b) (h : BranchFiber y t p q s)
    (hv : CurvePlace D v) (hc : CurveField D M) (ht : ∀ l, t l ∈ D)
    (ha : b.A = ∅) (hm : b.mark = some i) (hh : HasHamilton y) :
    HamiltonZero t i := by
  obtain ⟨e,he⟩ := hc.residue_equiv hv
  letI := residue_charZero e.toRingHom
  obtain ⟨A,hA,hM⟩ := H.marked_motion h ha hm
  obtain ⟨x,hx,hx',hg⟩ := hh
  have hA' : HasHamilton A := ⟨x,hx,hx',hg.trans hA⟩
  have hz := hc.hamilton_motion hv H.inj H.labels
    (fun l => ⟨⟨t l,ht l⟩,rfl⟩) hM hA'
  let j := D.val.toRingHom.comp e.symm.toRingHom
  have ht' : j ∘ u = t := by
    funext l
    exact congrArg D.val (e.symm_apply_eq.mpr ((H.labels l).unique (he ⟨_,ht l⟩)))
  rw [← ht']
  exact hz.map j

end Septic
