import Septic.SepticTheta
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 44, §9. Свободные константы остаются независимыми
над полем малой модели септики. -/
namespace Septic
open IntermediateField
variable {F k Ω ι : Type} [Field F] [Field k] [Field Ω] [Algebra F k] [Algebra k Ω]
    [Algebra F Ω] [IsScalarTower F k Ω] {a b c : Ω} {x : Label → Ω}

theorem independent_over_coeff (hi : AlgebraicIndependent k ![a,b,c])
    {v : ι → k} (hv : AlgebraicIndependent F v) :
    AlgebraicIndependent (coeffField F a b c) (algebraMap k Ω ∘ v) := by
  let y := ![a,b,c]
  let z := algebraMap k Ω ∘ v
  have hh : AlgebraicIndependent F (Sum.elim y z) := hv.sumElim_comp hi
  have hs : AlgebraicIndependent F (Sum.elim z y) := by
    have he : Sum.elim z y = Sum.elim y z ∘ Equiv.sumComm ι (Fin 3) := by
      funext i; cases i <;> rfl
    rw [he]
    exact hh.comp _ (Equiv.sumComm _ _).injective
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hs).2

theorem independent_over_labels [CharZero Ω] [IsAlgClosed Ω]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    {v : ι → k} (hv : AlgebraicIndependent F v) :
    AlgebraicIndependent (labelField F x) (algebraMap k Ω ∘ v) := by
  let C := coeffField F a b c
  let L := labelField C x
  let A := labelField F x
  obtain ⟨_,_,_,hr⟩ := over_coeff hx (le_refl C)
  letI : FiniteDimensional C L := (label_galois hr).1
  letI : Algebra.IsAlgebraic C L := ⟨fun z => (IsIntegral.of_finite C z).isAlgebraic⟩
  have ha : AlgebraicIndependent L (algebraMap k Ω ∘ v) :=
    (independent_over_coeff hi hv).extendScalars L
  have he : A ≤ L.restrictScalars F :=
    adjoin_le_iff.mpr (fun z hz => subset_adjoin C _ hz)
  letI : Algebra A L := (inclusion he).toAlgebra
  letI : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ha.restrictScalars (algebraMap A L).injective

theorem labels_trdeg_bound [CharZero Ω] (hk : Algebra.trdeg F k = 4)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : Algebra.trdeg (labelField F x) Ω ≤ 4 := by
  let A := labelField F x
  have hh := (triple_basis hi hx.roots hx.inj ht crossSlots).1.restrictScalars
    (algebraMap F k).injective
  have hu : AlgebraicIndependent F (labelIn F x ∘ crossSlots) := AlgebraicIndependent.of_comp A.val hh
  have hl : 3 ≤ Algebra.trdeg F A := by simpa using hu.cardinalMk_le_trdeg
  have he := trdeg_add_eq F A (A := Ω)
  rw [← trdeg_add_eq F k (A := Ω),hk,ht] at he
  change Algebra.trdeg A Ω ≤ (↑(4:ℕ) : Cardinal)
  rw [← Order.lt_succ_iff,Cardinal.succ_natCast]
  by_contra! h
  have hn := (add_le_add hl h).trans he.le
  norm_num at hn

end Septic
