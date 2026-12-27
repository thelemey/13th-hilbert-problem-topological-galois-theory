import Septic.GeneratorFamily
import Septic.Invariants
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 40, предложение 1. Аддитивные инварианты внешнего
произведения трёх сопряжённых дифференциалов исчезают при независимости
значения от выбора образующего. -/
namespace Septic
open IntermediateField

variable {k E A M : Type} [Field k] [Field E] [Field A] [Field M]
    [Algebra k E] [Algebra E A] [Algebra E M] [Algebra k M] [IsScalarTower k E M]

noncomputable def orbitForm (k : Type) [Field k] [Algebra k M]
    (σ : Fin 3 → A →ₐ[E] M) (y : A) : Forms k M 3 :=
  wedge k (fun i => σ i y)

theorem orbitForm_scale (σ : Fin 3 → A →ₐ[E] M) (c : k) (y : A) :
    orbitForm k σ (algebraMap E A (algebraMap k E c) * y) = (c^3) • orbitForm k σ y := by
  unfold orbitForm
  rw [← wedge_scale]
  simp only [map_mul,AlgHom.commutes,← IsScalarTower.algebraMap_apply k E M,Algebra.smul_def]

theorem additive_form [CharZero k] [IsAlgClosed k] {H : Type*} [AddCommGroup H]
    (σ : Fin 3 → A →ₐ[E] M) (I : Forms k M 3 →+ H)
    (hi : ∀ y z : A, y ∉ (⊥ : IntermediateField E A) → z ∉ (⊥ : IntermediateField E A) →
      I (orbitForm k σ y) = I (orbitForm k σ z))
    {y : A} (hy : y ∉ (⊥ : IntermediateField E A)) : I (orbitForm k σ y) = 0 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) (by decide : 0 < 3)
  have hn : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  apply Invariants.additive_vanishing I _ hc
  rw [← orbitForm_scale]
  exact hi _ _ (scalar_outside hy ((map_ne_zero _).mpr hn)) hy

end Septic
