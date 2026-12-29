import Septic.StrongRelations
import Septic.GaloisTorsion
import Septic.InvariantAxis

/-! Записка 49, §7. Перенос через перемену модели
с фиксацией всех точек 2-примарного кручения. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine Quarter Twist Deformation IntermediateField
open scoped Classical
variable {B M F : Type} [Field B] [Field M] [Field F] [Algebra B M] [Algebra F M]
    [CharZero B] [CharZero M] {W : WeierstrassCurve B} [W.IsElliptic]
    {C : VariableChange M} {V : WeierstrassCurve M}

noncomputable def actEquiv (W : WeierstrassCurve B) (σ : M ≃ₐ[B] M) :
    Points W M ≃+ Points W M :=
  { (galoisAction W M).act σ with
    invFun := (galoisAction W M).act σ⁻¹
    left_inv := (galoisAction W M).inv' σ
    right_inv := (galoisAction W M).inv σ }

theorem lifted_change [V.IsElliptic] (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728)
    (hv : (model W.j).baseChange M = V) (hc : C • W.baseChange M = V)
    {P : Label → (W.baseChange M).toAffine.Point}
    (h : ∀ g : A7, ∃ σ : M ≃ₐ[B] M,
      (∀ i, Point.map σ.toAlgHom (P i) = P (g • i)) ∧
        (∀ x : M, IsAlgebraic F x → IsAlgebraic F (σ x)) ∧
        ∀ Q : Points W M, TwoPrimary Q → Point.map σ.toAlgHom Q = Q)
    (hf : algebraicClosure F M = ⊥) :
    Lifted F (changeEquiv hc ∘ P) := by
  intro g
  obtain ⟨σ,hσ,ha,htor⟩ := h g
  let e := changeEquiv hc
  let φ := e.symm.trans ((actEquiv W σ).trans e)
  have he (Q) : φ (e Q) = e (Point.map σ.toAlgHom Q) := by
    change e (Point.map σ.toAlgHom (e.symm (e Q))) = _
    rw [e.symm_apply_apply]
  refine ⟨σ.toRingEquiv,φ,?_,?_,?_,fun i => (he (P i)).trans (congrArg e (hσ i)),?_⟩
  · intro x
    have hh := mem_algebraicClosure_iff.mpr (ha _ (isAlgebraic_algebraMap x))
    rw [hf] at hh
    obtain ⟨y,hy⟩ := mem_bot.mp hh
    exact ⟨y,hy.symm⟩
  · intro T
    obtain ⟨Q,rfl⟩ := e.surjective T
    rw [he]
    cases Q with
    | zero => rfl
    | @some x y hp =>
      rw [Point.map_some]
      exact congrArg Option.some (axis_commutes h₀ h₁ (hc.trans hv.symm) σ x).symm
  · intro T ht
    obtain ⟨Q,rfl⟩ := e.surjective T
    have hh : TwoPrimary Q := by
      have hu := ht.map e.symm.toAddMonoidHom
      simpa using hu
    rw [he,htor _ hh]
  intro T ht
  obtain ⟨Q,rfl⟩ := e.surjective T
  rw [he]
  cases Q with
  | zero =>
    exact ht
  | @some x y hp =>
    have hx : IsAlgebraic F (changeX C x) := by
      by_contra hn
      exact ht ⟨_,rfl,hn⟩
    have hw := ha _ hx
    rw [axis_commutes h₀ h₁ (hc.trans hv.symm)] at hw
    rintro ⟨u,hu,hn⟩
    have hh : changeX C (σ x) = u := Option.some.inj hu
    exact hn (hh ▸ hw)

end Septic.Diagram.Pointed
