import Mathlib.FieldTheory.Differential.Basic

/-! Записки 39, 42. Продолжение дифференцирования на произвольное
алгебраическое расширение в характеристике нуль. Значения определяются
на простых расширениях и сравниваются в полях с двумя образующими. -/

namespace Septic
open IntermediateField
open scoped IntermediateField Differential

variable {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero F]
    [Algebra.IsAlgebraic F M]

section Absolute
variable (F) [Differential F]

noncomputable def localValue (x : M) : M :=
  letI : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  ((⟨x,mem_adjoin_simple_self F x⟩ : F⟮x⟯)′ : F⟮x⟯)

theorem localValue_eq (B : IntermediateField F M) [FiniteDimensional F B] (y : B) :
    localValue F (y : M) = (y′ : B) := by
  letI : FiniteDimensional F F⟮(y : M)⟯ := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := F) (y : M)).isIntegral
  let j : F⟮(y : M)⟯ →ₐ[F] B := inclusion (adjoin_simple_le_iff.mpr y.property)
  let a : F⟮(y : M)⟯ := ⟨y,mem_adjoin_simple_self F (y : M)⟩
  exact congrArg (fun z : B => (z : M)) (Differential.algHom_deriv' j j.injective a)

theorem localValue_ops (x y : M) :
    localValue F (x+y) = localValue F x + localValue F y ∧
    localValue F (x*y) = x * localValue F y + y * localValue F x := by
  let B := F⟮x,y⟯
  letI : FiniteDimensional F B := finiteDimensional_adjoin_pair
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
    (Algebra.IsAlgebraic.isAlgebraic (R := F) y).isIntegral
  let a : B := ⟨x,mem_adjoin_pair_left F x y⟩
  let b : B := ⟨y,mem_adjoin_pair_right F x y⟩
  have ha := localValue_eq F B a
  have hb := localValue_eq F B b
  constructor
  · have h := localValue_eq F B (a+b)
    rw [map_add] at h
    change localValue F (x+y) = (a′ : B).val + (b′ : B).val at h
    rw [← ha, ← hb] at h
    exact h
  · have h := localValue_eq F B (a*b)
    rw [Differential.deriv.leibniz, smul_eq_mul, smul_eq_mul] at h
    change localValue F (x*y) = x * (b′ : B).val + y * (a′ : B).val at h
    rw [← ha, ← hb] at h
    exact h

theorem localValue_map (M : Type) [Field M] [Algebra F M] [Algebra.IsAlgebraic F M] (a : F) :
    localValue F (algebraMap F M a) = algebraMap F M a′ := by
  let B : IntermediateField F M := ⊥
  have h := localValue_eq F B (algebraMap F B a)
  rw [deriv_algebraMap] at h
  exact h

end Absolute

variable {k : Type} [Field k] [Algebra k F] [Algebra k M] [IsScalarTower k F M]

theorem extend_algebraic (δ : Derivation k F F) :
    ∃ d : Derivation k M M, ∀ a : F, d (algebraMap F M a) = algebraMap F M (δ a) := by
  letI : Differential F := ⟨δ.restrictScalars ℤ⟩
  let D : M → M := localValue F
  have he (a : F) : D (algebraMap F M a) = algebraMap F M (δ a) := localValue_map F M a
  have hc (a : k) : D (algebraMap k M a) = 0 := by
    rw [IsScalarTower.algebraMap_apply k F M, he, δ.map_algebraMap, map_zero]
  unfold D at hc
  let d : Derivation k M M := {
    toFun := D
    map_add' := fun x y => (localValue_ops F x y).1
    map_smul' := fun a b => by
      change localValue F (a • b) = a • localValue F b
      rw [Algebra.smul_def, (localValue_ops F _ _).2, hc, mul_zero, add_zero, Algebra.smul_def]
    map_one_eq_zero' := by simpa using hc 1
    leibniz' := fun x y => (localValue_ops F x y).2 }
  exact ⟨d,he⟩

end Septic
