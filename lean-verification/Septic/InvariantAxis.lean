import Septic.MovingRelations
import Septic.ChangeGroup

/-! Записка 49, §6. Перенос соотношений не зависит от выбора
квадратного корня при приведении к короткой форме. Абсцисса после
замены определена над исходным полем размеченной кубики. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine Quarter Twist
open scoped Classical
variable {B M F : Type} [Field B] [Field M] [Field F] [Algebra B M] [Algebra F M]
    [CharZero B] [CharZero M] {W : WeierstrassCurve B} [W.IsElliptic]
    {C : VariableChange M} {V : WeierstrassCurve M}

theorem axis_commutes (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728)
    (hc : C • W.baseChange M = (model W.j).baseChange M)
    (σ : M ≃ₐ[B] M) (x : M) : σ (changeX C x) = changeX C (σ x) := by
  have hu := scale_square W h₀ h₁ hc
  have hr : (W.baseChange M).b₂+12*C.r = 0 := by
    have hh := congrArg WeierstrassCurve.b₂ hc
    rw [variableChange_b₂,base_model,show (model (algebraMap B M W.j)).b₂ = 0 by
      simp [model,short,b₂]] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (C.u⁻¹).ne_zero)
  have he : σ C.r = C.r := by
    unfold WeierstrassCurve.baseChange at hr
    rw [map_b₂] at hr
    have hh := congrArg σ hr
    rw [map_add,map_mul,map_ofNat,σ.commutes,map_zero] at hh
    linear_combination (hh-hr)/12
  rw [changeX,changeX,hu,map_div₀,map_sub,σ.commutes,he]

theorem permuted_change [V.IsElliptic] (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728)
    (hv : (model W.j).baseChange M = V) (hc : C • W.baseChange M = V)
    {P : Label → (W.baseChange M).toAffine.Point}
    (h : ∀ g : A7, ∃ σ : M ≃ₐ[B] M,
      (∀ i, Point.map σ.toAlgHom (P i) = P (g • i)) ∧
        ∀ x : M, IsAlgebraic F x → IsAlgebraic F (σ x)) :
    Cubic.Permuted F (changeEquiv hc ∘ P) := by
  intro g
  obtain ⟨σ,hσ,ha⟩ := h g
  let e := changeEquiv hc
  let φ := e.toAddMonoidHom.comp ((Point.map σ.toAlgHom).comp e.symm.toAddMonoidHom)
  have he (Q) : φ (e Q) = e (Point.map σ.toAlgHom Q) := by
    change e (Point.map σ.toAlgHom (e.symm (e Q))) = _
    rw [e.symm_apply_apply]
  refine ⟨φ,fun i => (he (P i)).trans (congrArg e (hσ i)),?_⟩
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
