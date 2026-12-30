import Septic.MotionsLiftAction
import Septic.MotionsGenerated

/-! Записка 61. §6. Спуск инвариантной монической подстановки с точным равенством многочленов. -/
namespace Septic.Motions
open IntermediateField Polynomial Module
open scoped Classical IntermediateField
variable {k K L M G : Type} [Field k] [Field K] [Field L] [Field M] [Group G]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {n m d : ℕ} {x : Fin n → L} {f : K[X]}

variable [Algebra k M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

omit [Algebra k K] [Algebra k L] [IsScalarTower k K L] in
theorem fixed_descent [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional L M]
    (α : G ≃* (L ≃ₐ[K] L)) (τ : G →* (M ≃ₐ[k] M))
    (hτ : ∀ s l, τ s (algebraMap L M l) = algebraMap L M (α s l))
    {P : M[X]} (hm : P.Monic) (hc : P.coeff 0 = 0) (hp : 0 < P.natDegree)
    (hf : ∀ s, P.map (τ s).toRingEquiv.toRingHom = P) :
    ∃ D : IntermediateField K M,
      FiniteDimensional K D ∧ finrank K D = finrank L M ∧ MeetInBase K L D M ∧
      adjoin D (Set.range (algebraMap L M)) = ⊤ ∧ IsGalois D M ∧
      (∃ π : G ≃* (M ≃ₐ[D] M), ∀ g z, π g (algebraMap L M z) = algebraMap L M (α g z)) ∧
      ∃ Q : D[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.coeff 0 = 0 ∧
        Q.map (algebraMap D M) = P := by
  obtain ⟨γ,hγ,he⟩ := lift_action α τ hτ
  have hh : LinearSection.FixedClass γ P := by
    intro g
    refine ⟨1,one_ne_zero,fun i _ => ?_⟩
    rw [he,one_mul,fixed_coeff_iff.mp hf]
  obtain ⟨Q,hq,hd,h0,hq'⟩ := LinearSection.descend hh hp
  rw [hc,Polynomial.C_0,sub_zero,hm.leadingCoeff,inv_one,Polynomial.C_1,mul_one] at hq'
  letI : FiniteDimensional K M := FiniteDimensional.trans K L M
  obtain ⟨π,hπ⟩ := diagonal_action α γ hγ
  exact ⟨fixedField γ.range,inferInstance,diagonal_degree α γ hγ,diagonal_meet α γ hγ,
    diagonal_generate α γ hγ,galois_fixed _,⟨π,fun g z => (hπ g _).trans (hγ g z)⟩,
    Q,hq,hd,h0,hq'⟩

end Septic.Motions
