import Septic.InvariantPair

/-! Записка 44, §9. Третий инвариант дополняет первые два
до независимой тройки над малым полем констант. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {A : IntermediateField F Ω} {x y : Label → Ω} {p q : Ω}

theorem invariant_third (hi : AlgebraicIndependent F (normalized y ∘ crossSlots))
    (f g : Ω) : ∃ h ∈ invariantCross F y, Transcendental F⟮f,g⟯ h := by
  let I := invariantCross F y
  let D := F⟮f,g⟯
  let L := algebraicClosure D Ω
  by_contra hn
  have he (a : I) : IsAlgebraic D (a : Ω) :=
    Classical.byContradiction fun hh => hn ⟨a,a.property,hh⟩
  have hm (i : Label) : normalized y i ∈ L := mem_algebraicClosure_iff.mpr
    (transport_algebraic (RingHom.id Ω) he (normalized_algebraic F y i))
  let z (i : Fin 3) : L := ⟨normalized y (crossSlots i),hm _⟩
  have hz : AlgebraicIndependent F z := AlgebraicIndependent.of_comp (L.val.restrictScalars F) hi
  letI : FaithfulSMul D L :=
    (faithfulSMul_iff_algebraMap_injective D L).mpr (algebraMap D L).injective
  have hl := hz.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F D,trdeg_eq_zero (R := D),add_zero] at hl
  have hd := trdeg_generators F ![f,g]
  have hr : Set.range ![f,g] = {f,g} := by ext a; simp [eq_comm,or_comm]
  rw [hr] at hd
  have hh := hl.trans hd
  norm_num at hh

theorem critical_invariants [CharZero Ω] (hx : Function.Injective x) (hm : ∀ i, x i ∈ A)
    (hp : Transcendental A p) (hq : Transcendental A⟮p⟯ q)
    (hy : Function.Injective (criticalImage p q x))
    (hi : AlgebraicIndependent F (normalized x ∘ crossSlots)) :
    let I := invariantCross F (criticalImage p q x)
    ∃ f ∈ I, ∃ g ∈ I, ∃ h ∈ I, AlgebraicIndependent A ![f,g] ∧
      AlgebraicIndependent F ![f,g] ∧ Transcendental F⟮f,g⟯ h := by
  intro I
  obtain ⟨f,hf,g,hg,ha⟩ := invariant_pair hx hm hp hq hy
  obtain ⟨h,hh,hn⟩ := invariant_third (critical_independence hm hp hq hi) f g
  exact ⟨f,hf,g,hg,h,hh,ha,ha.restrictScalars (algebraMap F A).injective,hn⟩

end Septic
