import Septic.ParameterMotion

/-! Записка 61. §6. Действие на коэффициентах поля произвольного независимого набора. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {L M I : Type} [Field L] [Field M] [Algebra L M] {v : I → M}

theorem tuple_motion (hi : AlgebraicIndependent L v) {N : IntermediateField L M}
    (hn : adjoin L (Set.range v) = N) (e : L ≃+* L) :
    ∃ σ : N ≃+* N,
      (∀ a : L, σ (algebraMap L N a) = algebraMap L N (e a)) ∧
      ∀ (i : I) (x : N), x.val = v i → σ x = x := by
  let A := MvPolynomial I L
  let m := MvPolynomial.mapEquiv I e
  let b : FractionRing A ≃+* FractionRing A := IsFractionRing.ringEquivOfRingEquiv m
  let w := hi.aevalEquivField.trans (equivOfEq hn)
  let σ := w.symm.toRingEquiv.trans (b.trans w.toRingEquiv)
  refine ⟨σ,fun a => ?_,fun i x hx => ?_⟩
  · change w (b (w.symm (algebraMap L N a))) = _
    rw [w.symm.commutes]
    change w (b (algebraMap A (FractionRing A) (MvPolynomial.C a))) = _
    rw [show b = IsFractionRing.ringEquivOfRingEquiv m from rfl,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap,MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C]
    exact w.commutes _
  let q := MvPolynomial.X (R:=L) i
  let p := algebraMap A (FractionRing A) q
  have hv : w p = x := Subtype.ext
    ((hi.aevalEquivField_algebraMap_apply_coe q).trans ((MvPolynomial.aeval_X _ _).trans hx.symm))
  have hb : b p = p := by
    unfold p b m q
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_X]
  change w (b (w.symm x)) = x
  rw [← hv,w.symm_apply_apply,hb]

end Septic.Motions
