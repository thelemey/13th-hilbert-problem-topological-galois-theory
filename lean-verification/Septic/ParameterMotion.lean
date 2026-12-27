import Septic.AmbientAutomorphism

/-! Записка 44, §9. Замена рационального параметра с одновременным
действием на коэффициентах. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem parameter_motion {t u : Ω} (ht : Transcendental E t) (hu : Transcendental E u)
    (he : u ∈ E⟮t⟯) (he' : t ∈ E⟮u⟯) (e : E ≃+* E) :
    ∃ σ : E⟮t⟯ ≃+* E⟮t⟯,
      (∀ a : E, σ (algebraMap E E⟮t⟯ a) = algebraMap E E⟮t⟯ (e a)) ∧
      (σ ⟨t,mem_adjoin_simple_self E t⟩ : Ω) = u := by
  let X := adjoin E (Set.range ![t])
  let Y := adjoin E (Set.range ![u])
  have hi := algebraicIndependent_iff_transcendental.mpr ht
  have hj := algebraicIndependent_iff_transcendental.mpr hu
  have hx : X = E⟮t⟯ := by
    have hh : Set.range ![t] = {t} := by ext a; simp [eq_comm]
    unfold X
    rw [hh]
  have hy : Y = E⟮t⟯ := by
    have hh : Set.range ![u] = {u} := by ext a; simp [eq_comm]
    unfold Y
    rw [hh]
    exact le_antisymm (adjoin_simple_le_iff.mpr he) (adjoin_simple_le_iff.mpr he')
  let A := MvPolynomial (Fin 1) E
  let m := MvPolynomial.mapEquiv (Fin 1) e
  let b : FractionRing A ≃+* FractionRing A := IsFractionRing.ringEquivOfRingEquiv m
  let v := hi.aevalEquivField.trans (equivOfEq hx)
  let w := hj.aevalEquivField.trans (equivOfEq hy)
  let σ := v.symm.toRingEquiv.trans (b.trans w.toRingEquiv)
  refine ⟨σ,fun a => ?_,?_⟩
  · change w (b (v.symm (algebraMap E E⟮t⟯ a))) = _
    rw [v.symm.commutes]
    change w (b (algebraMap A (FractionRing A) (MvPolynomial.C a))) = _
    rw [show b = IsFractionRing.ringEquivOfRingEquiv m from rfl,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap,MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C]
    exact w.commutes _
  · let q := MvPolynomial.X (R := E) (0 : Fin 1)
    let p := algebraMap A (FractionRing A) q
    have hv : v p = ⟨t,mem_adjoin_simple_self E t⟩ := Subtype.ext
      ((hi.aevalEquivField_algebraMap_apply_coe q).trans (MvPolynomial.aeval_X _ _))
    have hb : b p = p := by
      unfold p b m q
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,MvPolynomial.mapEquiv_apply,
        MvPolynomial.map_X]
    change (w (b (v.symm _)) : Ω) = _
    rw [← hv,v.symm_apply_apply,hb]
    exact (hj.aevalEquivField_algebraMap_apply_coe q).trans (MvPolynomial.aeval_X _ _)

end Septic
