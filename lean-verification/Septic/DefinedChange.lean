import Septic.MarkField

/-! Записка 49, §§4–7. Над одним полем определены все замены на заданную короткую модель. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

variable {B : Type} [Field B] [Algebra B M] {T : IntermediateField B M}

theorem DefinedPoint.change {Z V : WeierstrassCurve M} [Z.IsElliptic] [V.IsElliptic]
    {C : VariableChange M} {P : Z.toAffine.Point} (hp : DefinedPoint A P)
    (hc : C • Z = V) (hu : ∃ U : VariableChange T, U.baseChange M = C)
    (ha : ∀ t ∈ T, t ∈ A) : DefinedPoint A (changeEquiv hc P) := by
  obtain ⟨U,rfl⟩ := hu
  cases P with
  | zero => exact ⟨A.zero_mem,A.zero_mem⟩
  | @some x y _ =>
    have h₀ : (x : M) ∈ A := hp.1
    have h₁ : (y : M) ∈ A := hp.2
    have hr := A.sub_mem h₀ (ha _ U.r.property)
    have h := ha _ (U.u : T).property
    exact ⟨A.div_mem hr (pow_mem h 2),A.div_mem
      (A.sub_mem (A.sub_mem h₁ (A.mul_mem (ha _ U.s.property) hr)) (ha _ U.t.property))
      (pow_mem h 3)⟩

theorem change_over [CharZero B] [CharZero M]
    {Z : WeierstrassCurve B} [Z.IsElliptic] (h₀ : Z.j ≠ 0) (h₁ : Z.j ≠ 1728)
    (hu : ∃ U : VariableChange T, U • Z.baseChange T = (model Z.j).baseChange T)
    {C : VariableChange M} (hc : C • Z.baseChange M = (model Z.j).baseChange M) :
    ∃ U : VariableChange T, U.baseChange M = C := by
  obtain ⟨U,hU⟩ := hu
  apply descends C hc T
  have he : (C.u:M)^2 = (algebraMap T M (U.u:T))^2 := by
    rw [scale_square Z h₀ h₁ hc,← map_pow,scale_square Z h₀ h₁ hU,
      ← IsScalarTower.algebraMap_apply B T M]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h]; exact (U.u:T).property
  rw [h]
  exact T.neg_mem (U.u:T).property

theorem IsBlock.defined [CharZero M] [CharZero B]
    {F : IntermediateField k M} {p : F} {P : Label → Points (model p) M}
    {i : Fin 3} {h : RegularPencil x t U W z} {hx : RootLabels a b c x}
    (hb : IsBlock h hx i p P) {Z : WeierstrassCurve B} [Z.IsElliptic]
    (he : Z.baseChange M = pointed (centered U W z i))
    (hj : algebraMap B M Z.j = familyJ U W z i)
    (hu : ∃ U : VariableChange T, U • Z.baseChange T = (model Z.j).baseChange T)
    (ha : ∀ t ∈ T, t ∈ A) (hm : ∀ m, DefinedPoint A (h.points hx i m)) :
    ∀ m, DefinedPoint A (P m) := by
  letI := h.centered_elliptic i
  obtain ⟨hp,hp₀,hp₁,_,hV,C,hC,rfl⟩ := hb
  have hj' : algebraMap B M Z.j = algebraMap F M p := hj.trans hp.symm
  have h₀ : Z.j ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hj'
    exact hp₀ ((map_eq_zero_iff _ (algebraMap F M).injective).mp hj'.symm)
  have h₁ : Z.j ≠ 1728 := by
    intro hz
    rw [hz,map_ofNat] at hj'
    exact hp₁ ((algebraMap F M).injective (hj'.symm.trans (map_ofNat _ _).symm))
  have hc : C • Z.baseChange M = (model Z.j).baseChange M := by
    rw [he,hC,base_model,base_model,hj']
  exact fun m => (hm m).change hC (change_over h₀ h₁ hu hc) ha

end Septic.Diagram
