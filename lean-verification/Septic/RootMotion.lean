import Septic.SepticWedge
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 39, §1. Три различных корня общей септики образуют
базис трансцендентности. Перевод одной тройки в другую фиксирует
все три коэффициента. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem extend_between_bases [IsAlgClosed Ω] {ι : Type} {x y : ι → Ω}
    (hx : IsTranscendenceBasis k x) (hy : IsTranscendenceBasis k y) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ i, σ (x i) = y i := by
  let X := adjoin k (Set.range x)
  let Y := adjoin k (Set.range y)
  letI : IsAlgClosure X Ω := ⟨inferInstance,hx.isAlgebraic_field⟩
  letI : IsAlgClosure Y Ω := ⟨inferInstance,hy.isAlgebraic_field⟩
  let e := hx.1.aevalEquivField.symm.trans hy.1.aevalEquivField
  let τ := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have he (z : X) : τ (algebraMap X Ω z) = algebraMap Y Ω (e z) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv z
  have hk (a : k) : τ (algebraMap k Ω a) = algebraMap k Ω a := by
    conv_lhs => rw [IsScalarTower.algebraMap_apply k X Ω,he,e.commutes]
    exact (IsScalarTower.algebraMap_apply k Y Ω a).symm
  refine ⟨AlgEquiv.ofRingEquiv hk,?_⟩
  intro i
  let p := MvPolynomial.X (R := k) i
  let w := algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) p
  have hx' : algebraMap X Ω (hx.1.aevalEquivField w) = x i :=
    (hx.1.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _)
  have hy' : algebraMap Y Ω (hy.1.aevalEquivField w) = y i :=
    (hy.1.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _)
  change τ (x i) = _
  rw [← hx',he,show e (hx.1.aevalEquivField w) = hy.1.aevalEquivField w by simp [e],hy']

private theorem quadratic_difference {a b c a' b' c' x : Ω}
    (h : f a b c x = 0) (h' : f a' b' c' x = 0) :
    (a-a') * x^2 + (b-b') * x + (c-c') = 0 := by
  apply mul_left_cancel₀ (root_ne_zero h)
  unfold f at h h'
  linear_combination h - h'

theorem coefficients_unique {a b c a' b' c' x y z : Ω}
    (hx : f a b c x = 0) (hy : f a b c y = 0) (hz : f a b c z = 0)
    (hx' : f a' b' c' x = 0) (hy' : f a' b' c' y = 0) (hz' : f a' b' c' z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    a = a' ∧ b = b' ∧ c = c' := by
  have ex := quadratic_difference hx hx'
  have ey := quadratic_difference hy hy'
  have ez := quadratic_difference hz hz'
  have h₁ : (a-a') * (x+y) + (b-b') = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination ex - ey
  have h₂ : (a-a') * (x+z) + (b-b') = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxz)
    linear_combination ex - ez
  have ha : a = a' := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination h₁ - h₂
  have hb : b = b' := by simpa [ha,sub_eq_zero] using h₁
  exact ⟨ha,hb,by simpa [ha,hb,sub_eq_zero] using ex⟩

variable [CharZero Ω] {a b c : Ω} {x : Label → Ω}
    (h : AlgebraicIndependent k ![a,b,c]) (hr : ∀ i, f a b c (x i) = 0)
    (hi : Function.Injective x) (ht : Algebra.trdeg k Ω = 3)

include h hr hi ht in
theorem triple_basis (u : Triple) : IsTranscendenceBasis k (x ∘ u) := by
  have hw := root_wedge h (hr (u 0)) (hr (u 1)) (hr (u 2))
    (hi.ne (u.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
    (hi.ne (u.injective.ne (by decide : (0 : Fin 3) ≠ 2)))
    (hi.ne (u.injective.ne (by decide : (1 : Fin 3) ≠ 2)))
  have he : x ∘ u = ![x (u 0),x (u 1),x (u 2)] := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact ((wedge_ne_iff_independent k _).mp hw).isTranscendenceBasis_of_trdeg_le_of_finite
    (by simp [ht])

include h hr hi ht in
theorem move_septic_triple [IsAlgClosed Ω] (u v : Triple) :
    ∃ σ : Ω ≃ₐ[k] Ω, (σ a = a ∧ σ b = b ∧ σ c = c) ∧ ∀ i, σ (x (u i)) = x (v i) := by
  obtain ⟨σ,hσ⟩ := extend_between_bases (triple_basis h hr hi ht u) (triple_basis h hr hi ht v)
  have hs (i : Fin 3) : f (σ a) (σ b) (σ c) (x (v i)) = 0 := by
    have hh : σ (x (u i)) = x (v i) := hσ i
    rw [← hh]
    simpa [f] using congrArg σ (hr (u i))
  refine ⟨σ,?_,hσ⟩
  exact coefficients_unique (hs 0) (hs 1) (hs 2) (hr _) (hr _) (hr _)
    (hi.ne (v.injective.ne (by decide))) (hi.ne (v.injective.ne (by decide)))
    (hi.ne (v.injective.ne (by decide)))

end Septic
