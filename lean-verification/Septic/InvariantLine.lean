import Septic.Constants
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 42, §5. Проективный спуск без выбора координат.
Нормируем представителя прямой на одном элементе исходного поля. -/
namespace Septic

variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [Algebra E F] {η : Derivation k F F}

def InvariantLine (E : Type) [Field E] [Algebra E F] (η : Derivation k F F) : Prop :=
  η ≠ 0 ∧ ∀ σ : F ≃ₐ[E] F, ∃ t : F, t ≠ 0 ∧ ∀ z, σ (η z) = t * η (σ z)

theorem direction_restrict [IsScalarTower k E F]
    (hs : ∀ a : E, η (algebraMap E F a) ∈ Set.range (algebraMap E F)) :
    ∃ δ : Derivation k E E, ExtendsDerivation δ η := by
  choose v hv using hs
  have hi := (algebraMap E F).injective
  let δ : Derivation k E E := {
    toFun := v
    map_add' := fun a b => hi (by rw [hv,map_add,map_add,map_add,hv,hv])
    map_smul' := fun a b => by
      change v (a • b) = a • v b
      apply hi
      rw [hv,Algebra.smul_def,Algebra.smul_def,map_mul (algebraMap E F),map_mul (algebraMap E F),hv,
        ← IsScalarTower.algebraMap_apply k E F,η.leibniz,η.map_algebraMap,
        smul_zero,add_zero,smul_eq_mul]
    map_one_eq_zero' := show v 1 = 0 from hi (by rw [hv,map_one,η.map_one_eq_zero,map_zero])
    leibniz' := fun x y => by
      change v (x*y) = x • v y + y • v x
      apply hi
      simp only [hv,map_mul,η.leibniz,smul_eq_mul,map_add] }
  exact ⟨δ,fun a => (hv a).symm⟩

omit [Algebra k E] in
theorem direction_nonzero [CharZero E] [Algebra.IsAlgebraic E F] (he : η ≠ 0) :
    ∃ a : E, η (algebraMap E F a) ≠ 0 := by
  by_contra! h
  apply he
  apply Derivation.ext
  intro z
  exact kills_algebraic η h (Algebra.IsAlgebraic.isAlgebraic z)

variable [CharZero E] [IsGalois E F] [FiniteDimensional E F] [IsScalarTower k E F]

theorem invariant_line_iff :
    InvariantLine E η ↔ η ≠ 0 ∧ ∃ a : F, a ≠ 0 ∧
      ∃ δ : Derivation k E E, ExtendsDerivation δ (a • η) := by
  constructor
  · rintro ⟨hne,hs⟩
    obtain ⟨b,hb⟩ := direction_nonzero (E := E) hne
    refine ⟨hne,_,inv_ne_zero hb,direction_restrict ?_⟩
    intro x
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨t,ht,he⟩ := hs σ
    rw [Derivation.smul_apply,smul_eq_mul,map_mul,map_inv₀,he,he,σ.commutes,
      σ.commutes,mul_inv_rev, mul_assoc,inv_mul_cancel_left₀ ht]
  · rintro ⟨hne,a,ha,δ,hδ⟩
    refine ⟨hne,fun σ => ⟨(σ a)⁻¹ * a,mul_ne_zero (inv_ne_zero ((map_ne_zero σ).mpr ha)) ha,?_⟩⟩
    intro z
    have hh := hδ.commutes σ z
    rw [Derivation.smul_apply,Derivation.smul_apply,smul_eq_mul,smul_eq_mul,map_mul] at hh
    rw [mul_assoc,← hh,inv_mul_cancel_left₀ ((map_ne_zero σ).mpr ha)]

end Septic
