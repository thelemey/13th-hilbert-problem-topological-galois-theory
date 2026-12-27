import Septic.InvariantFields
import Mathlib.RingTheory.Trace.Basic

/-! Записка 42, §1. След на первых интегралах произвольного
промежуточного поля A и размерность его ядра. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsGalois E M] [FiniteDimensional E M]
    {δ : Derivation k E E} {d : Derivation k M M}
    (hd : ExtendsDerivation δ d) (A : IntermediateField E M)

include hd in
theorem trace_derivation (x : M) :
    δ (Algebra.trace E M x) = Algebra.trace E M (d x) := by
  apply (algebraMap E M).injective
  rw [← hd _, trace_eq_sum_automorphisms, trace_eq_sum_automorphisms, map_sum]
  exact Finset.sum_congr rfl fun σ _ => (hd.commutes σ x).symm

omit [IsGalois E M] in
theorem trace_tower_multiplier (x : A) :
    Algebra.trace E M (x : M) = finrank A M • Algebra.trace E A x := by
  change Algebra.trace E M (algebraMap A M x) = _
  rw [← Algebra.trace_trace (S := A), Algebra.trace_algebraMap, map_nsmul]

variable [CharZero E]

include hd in
theorem trace_constant (x : A) (hx : d x = 0) : δ (Algebra.trace E A x) = 0 := by
  have he := trace_derivation hd (x : M)
  rw [hx, map_zero,trace_tower_multiplier, map_nsmul, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr finrank_pos.ne')

/-- The composite of the two inclusions has image exactly A ∩ ker d. -/
def constantInclusion : intersection hd.field A →ₐ[constants δ] A where
  toFun z := ⟨z.val.val,z.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

omit [CharZero E] [IsGalois E M] [FiniteDimensional E M] in
theorem mem_constantInclusion (x : A) :
    x ∈ Set.range (constantInclusion hd A) ↔ d (x : M) = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact z.val.property
  · intro hx
    exact ⟨⟨⟨x,hx⟩,x.property⟩,rfl⟩

local instance (priority := high) : SMul (constants δ) (intersection hd.field A) :=
  Algebra.toSMul

local instance (priority := high) : Module (constants δ) (intersection hd.field A) :=
  Algebra.toModule

noncomputable def constantTrace : intersection hd.field A →ₗ[constants δ] constants δ where
  toFun z := ⟨Algebra.trace E A (constantInclusion hd A z),
    trace_constant hd A _ z.val.property⟩
  map_add' a b := Subtype.ext (by
    change Algebra.trace E A (constantInclusion hd A (a+b)) = _ + _
    rw [map_add,map_add])
  map_smul' c z := Subtype.ext (by
    change Algebra.trace E A (constantInclusion hd A (c • z)) =
      (c : E) * Algebra.trace E A (constantInclusion hd A z)
    rw [map_smul, LinearMap.map_smul_of_tower, Algebra.smul_def]
    rfl)

theorem constantTrace_surjective : Function.Surjective (constantTrace hd A) := by
  have hn : constantTrace hd A 1 ≠ 0 := by
    intro he
    have hh : Algebra.trace E A (constantInclusion hd A 1) = 0 := congrArg Subtype.val he
    rw [map_one, ← map_one (algebraMap E A), Algebra.trace_algebraMap, nsmul_eq_mul,
      mul_one] at hh
    exact (Nat.cast_ne_zero.mpr finrank_pos.ne') hh
  intro c
  exact ⟨(c / constantTrace hd A 1) • (1 : intersection hd.field A), by
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]⟩

noncomputable def directionIndex :=
  finrank (constants δ) (LinearMap.ker (constantTrace hd A))

theorem directionIndex_spec (x : A) :
    (d (x : M) = 0 ∧ Algebra.trace E A x = 0) ↔
      ∃ z ∈ LinearMap.ker (constantTrace hd A), constantInclusion hd A z = x := by
  rw [← mem_constantInclusion hd A x]
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨z,LinearMap.mem_ker.mpr (Subtype.ext hz),rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩,congrArg Subtype.val (LinearMap.mem_ker.mp hz)⟩

theorem directionIndex_succ [FiniteDimensional (constants δ) hd.field] :
    1 + directionIndex hd A = finrank (constants δ) (intersection hd.field A) := by
  have he := (constantTrace hd A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constantTrace_surjective hd A), finrank_top,
    finrank_self] at he
  exact he

end Septic
