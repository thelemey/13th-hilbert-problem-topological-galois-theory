import Septic.FirstMotion
import Septic.CanonicalDegree
import Septic.ResidueConstants
import Septic.FiniteFrame

/-! Записка 46, лемма 4. Гамильтонова координата на редукции,
обращающаяся в нуль на единственной метке первого движения.
Кратность нуля гессиана не ограничивается. -/
namespace Septic
open Finset
open scoped WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {A X : Label → M} {a b c d : M}
    {i j : Label} {δ : Derivation F M M}

def HamiltonZero (t : Label → M) (i : Label) : Prop :=
  ∃ X : Label → M, ProjectivePair t X ∧ Hamilton X ∧ X i = 0

theorem HamiltonZero.map {t : Label → M} {N : Type} [Field N] (h : HamiltonZero t i)
    (j : M →+* N) : HamiltonZero (j ∘ t) i := by
  obtain ⟨x,he,hx,hi⟩ := h
  exact ⟨_,he.map j,hx.map j,by rw [Function.comp_apply,hi,map_zero]⟩

theorem HamiltonZero.pullback {t : Label → M} (h : HamiltonZero X i)
    (he : ProjectivePair t X) : HamiltonZero t i := by
  obtain ⟨x,hx,hh,hi⟩ := h
  exact ⟨x,he.trans hx,hh,hi⟩

theorem reduction_separated {u : Label → Resid v.valuationSubring}
    (hu : ∀ i, Reduces v.valuationSubring (A i) (u i)) (hi : Function.Injective u) :
    SeparatedValues v A :=
  fun i j he => ((hu i).sub (hu j)).val_eq (sub_ne_zero.mpr (hi.ne he))

theorem WeakPair.of_distinct [CharZero M] (h : WeakPair A X) (hi : Function.Injective A)
    (hx : Hamilton X) (hn : ∃ i, X i ≠ 0) : ProjectivePair A X := by
  refine h.dichotomy.resolve_right ?_
  rintro ⟨p,q,hp⟩
  obtain ⟨i,j,h₁,_,h₂,_,hne⟩ := hx.avoid_two hn q q
  exact hne (congrArg X (hi (((hp i).resolve_right h₁).trans
    ((hp j).resolve_right h₂).symm)))

theorem FirstMotion.reduces {t : Label → M} {u : Label → Resid v.valuationSubring}
    (h : FirstMotion v A t i) (ht : ∀ j, Reduces v.valuationSubring (t j) (u j)) (j : Label) :
    Reduces v.valuationSubring (A j) (u j) := by
  obtain ⟨a,ha⟩ := reduce_integral (h.small j).le
  have he := ha.val_lt.mp (h.small j)
  simpa only [sub_add_cancel,he,zero_add] using ha.add (ht j)

theorem CurveField.hamilton_motion [CharZero M] [IsAlgClosed F] [CharZero (Resid v.valuationSubring)]
    (h : CurveField F M) (hv : CurvePlace F v) {t : Label → M}
    {u : Label → Resid v.valuationSubring} (hi : Function.Injective u)
    (ht : ∀ j, Reduces v.valuationSubring (t j) (u j))
    (hf : ∀ j, ∃ a : F, algebraMap F M a = t j)
    (hm : FirstMotion v A t i) (hx : HasHamilton A) : HamiltonZero u i := by
  obtain ⟨x,hh,hn,he⟩ := hx
  obtain ⟨s,w,hs,hw,hh',hn'⟩ := hh.integral v.valuationSubring hn
  have hu := hm.reduces ht
  have hp := (he.symm.reduce hu hw).of_distinct hi hh' hn'
  refine ⟨w,hp,hh',(hw i).val_lt.mp ?_⟩
  have he' : ProjectivePair x (fun j => s*x j) :=
    ⟨s,0,0,1,by simpa using hs,fun j => by simp⟩
  obtain ⟨δ,hd⟩ := h.derivation
  have ht' (j) : δ (t j) = 0 := by
    obtain ⟨a,ha⟩ := hf j
    rw [← ha,δ.map_algebraMap]
  obtain ⟨h₁,h₂⟩ := h.first_motion hv hd ht' hm
  exact (hh.scale s).dominant (he.symm.trans he') (reduction_separated hu hi)
    (reduction_separated hw (hp.injective hi)) (fun j => (hw j).val_le) h₁ h₂

end Septic
