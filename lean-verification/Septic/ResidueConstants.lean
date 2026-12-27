import Septic.WeightedTransport
import Septic.CurveResidue
import Septic.ConjugateConfiguration

/-! Записка 46. Возвращаем редукцию в само поле констант.
Проективная нормировка предельной семёрки спускается туда же. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

open IsLocalRing
variable {D : IntermediateField k M}

theorem CurveField.residue_equiv [IsAlgClosed D] (h : CurveField D M) (hv : CurvePlace D v) :
    ∃ e : D ≃+* Resid v.valuationSubring,
      ∀ a : D, Reduces v.valuationSubring (a : M) (e a) := by
  obtain ⟨j,hj⟩ := residue_embedding (D := D) (V := v.valuationSubring)
    (fun a ha => hv.2 ⟨a,ha⟩)
  have he : Function.Surjective j := by
    intro b
    obtain ⟨x,hx⟩ := residue_surjective (R := v.valuationSubring) b
    have hr : Reduces v.valuationSubring (x : M) b := ⟨x,rfl,hx⟩
    obtain ⟨a,ha⟩ := h.residue hv hr.val_le
    exact ⟨a,(sub_eq_zero.mp ((hr.sub (hj a)).val_lt.mp ha)).symm⟩
  exact ⟨RingEquiv.ofBijective j ⟨j.injective,he⟩,hj⟩

theorem Hamiltonian.map {N : Type} [Field N] {x : Label → M} (h : Hamiltonian x)
    (j : M →+* N) : Hamiltonian (j ∘ x) := by
  obtain ⟨_,a,b,c,d,hd,hn,hx,_⟩ := h
  have he : ProjectivePair x (fractional a b c d ∘ x) :=
    ProjectivePair.fraction hd hn (fun i => rfl)
  exact (he.map j).hamiltonian (hx.map j)

def HamiltonOver (D : IntermediateField k M) (t : Label → M) : Prop :=
  ∃ x : Label → D, D.val ∘ x = t ∧ Hamiltonian x

theorem CurveField.hamilton_over [IsAlgClosed D] (h : CurveField D M) (hv : CurvePlace D v)
    (ht : ∀ i, t i ∈ D) {u : Label → Resid v.valuationSubring}
    (hu : ∀ i, Reduces v.valuationSubring (t i) (u i)) (hh : Hamiltonian u) :
    HamiltonOver D t := by
  obtain ⟨e,he⟩ := h.residue_equiv hv
  refine ⟨e.symm ∘ u,funext fun i => ?_,hh.map e.symm.toRingHom⟩
  have hi := (hu i).unique (he ⟨t i,ht i⟩)
  exact congrArg D.val (e.symm_apply_eq.mpr hi)

theorem HamiltonOver.reciprocal {l : M} (hl : l ∈ D) (ht : ∀ i, t i ∈ D)
    (hn : ∀ i, t i-l ≠ 0) (h : HamiltonOver D (recipAt l ∘ t)) :
    HamiltonOver D t := by
  obtain ⟨x,hx,hh⟩ := h
  let a : D := ⟨l,hl⟩
  let z (i) : D := ⟨t i,ht i⟩
  have he : x = recipAt a ∘ z := funext fun i => D.val.injective (congrFun hx i)
  rw [he] at hh
  exact ⟨z,rfl,hh.pullback (recip_projective (fun i hi => hn i (congrArg D.val hi)))⟩

end Septic
