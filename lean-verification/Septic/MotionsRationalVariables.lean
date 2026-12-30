import Septic.MotionsParameterAction

/-! Записка 61. §6. Рациональная модель произвольного числа переменных коэффициентов над полем корней. -/
namespace Septic.Motions
open IntermediateField Polynomial Cardinal
open scoped Classical IntermediateField
variable {k L E G : Type} [Field k] [Field L] [Field E] [Group G]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    {ρ : G →* (E ≃ₐ[k] E)} {σ : G →* (L ≃ₐ[k] L)} {P : E[X]}
    {n m : ℕ} {x : Fin n → L} {i j : Fin n} {f : L[X]}

set_option maxHeartbeats 800000 in
theorem rational_variables (σ : G →* (L ≃ₐ[k] L)) (s : ℕ) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (_ : Algebra L R)
      (_ : IsScalarTower k L R) (τ : G →* (R ≃ₐ[k] R)) (v : Fin s → R),
      (∀ g l, τ g (algebraMap L R l) = algebraMap L R (σ g l)) ∧ (∀ g i, τ g (v i) = v i) ∧
      AlgebraicIndependent L v ∧ adjoin L (Set.range v) = ⊤ ∧ Algebra.trdeg L R = s := by
  let A := MvPolynomial (Fin s) L
  let R := FractionRing A
  let v (i : Fin s) := algebraMap A R (MvPolynomial.X i)
  have hi : AlgebraicIndependent L v := (MvPolynomial.algebraicIndependent_X (Fin s) L).map'
    (f:=IsScalarTower.toAlgHom L A R) (IsFractionRing.injective _ _)
  let D := adjoin L (Set.range v)
  have hg : adjoin L (Set.range v) = ⊤ := by
    have hh (p : A) : algebraMap A R p ∈ D := by
      induction p using MvPolynomial.induction_on with
      | C a => exact D.algebraMap_mem a
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul]; exact mul_mem hp (subset_adjoin L _ (Set.mem_range_self i))
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (A:=A) z
    exact div_mem (hh p) (hh q)
  let e (g : G) : R ≃+* R :=
    IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv (Fin s) (σ g).toRingEquiv)
  have hc (g : G) (l : L) : e g (algebraMap L R l) = algebraMap L R (σ g l) := by
    change e g (algebraMap A R (MvPolynomial.C l)) = _
    rw [show e g = IsFractionRing.ringEquivOfRingEquiv
        (MvPolynomial.mapEquiv (Fin s) (σ g).toRingEquiv) from rfl,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap,MvPolynomial.mapEquiv_apply,MvPolynomial.map_C]
    rfl
  have hv (g : G) (i : Fin s) : e g (v i) = v i := by
    unfold e v
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,MvPolynomial.mapEquiv_apply,MvPolynomial.map_X]
  obtain ⟨τ,hτ,ht⟩ := parameter_action σ hg e hc hv
  refine ⟨R,inferInstance,_,_,inferInstance,τ,v,hτ,ht,hi,hg,?_⟩
  have hb : IsTranscendenceBasis L v := hi.isTranscendenceBasis_iff_isAlgebraic.mpr
    (IntermediateField.isAlgebraic_adjoin_iff_top.mp (by
      rw [hg]
      exact ⟨fun z => isAlgebraic_algebraMap (A:=R) (⟨z,by trivial⟩ : (⊤ : IntermediateField L R))⟩))
  exact hb.cardinalMk_eq_trdeg.symm.trans (mk_fin _)

end Septic.Motions
