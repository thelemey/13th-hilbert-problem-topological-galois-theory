import Septic.DifferentialCriterion
import Mathlib.Tactic.NormNum

/-! Записки 39 и 42. Поле первых интегралов и совместимость продолжений. -/

namespace Septic

variable {k M E : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra k E]

def constants (d : Derivation k M M) : IntermediateField k M where
  carrier := {x | d x = 0}
  add_mem' := fun {a b} ha hb => by
    change d (a + b) = 0
    rw [map_add, show d a = 0 from ha, show d b = 0 from hb, add_zero]
  mul_mem' := fun {a b} ha hb => by
    change d (a * b) = 0
    rw [d.leibniz, show d a = 0 from ha, show d b = 0 from hb,
      smul_zero, smul_zero, add_zero]
  algebraMap_mem' := d.map_algebraMap
  inv_mem' := fun a ha => by
    change d a⁻¹ = 0
    rw [d.leibniz_inv, show d a = 0 from ha, smul_zero]

theorem mem_constants (d : Derivation k M M) (x : M) : x ∈ constants d ↔ d x = 0 := Iff.rfl

theorem trdeg_constants [CharZero M] (d : Derivation k M M) (hne : d ≠ 0)
    (ht : Algebra.trdeg k M = 3) : Algebra.trdeg k (constants d) < 3 := by
  have hn : 1 ≤ Algebra.trdeg (constants d) M := by
    rw [Cardinal.one_le_iff_ne_zero]
    intro he
    haveI := trdeg_eq_zero_iff.mp he
    apply hne
    exact Derivation.ext fun a => zero_on_algebraic
      (overConstants d (constants d) (fun _ ha => ha)) (Algebra.IsAlgebraic.isAlgebraic a)
  by_contra! h
  have hh := add_le_add h hn
  rw [trdeg_add_eq, ht] at hh
  exact (by norm_num : ¬ (3 : Cardinal) + 1 ≤ 3) hh

/-- A field of parameters of smaller transcendence degree admits
a nonzero tangent direction over it. -/
theorem exists_direction [CharZero E] (F : IntermediateField k E)
    (h : Algebra.trdeg k F < Algebra.trdeg k E) :
    ∃ d : Derivation k E E, d ≠ 0 ∧ ∀ a ∈ F, d a = 0 := by
  haveI : Algebra.Transcendental F E := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    have he := trdeg_add_eq k F (A := E)
    rw [trdeg_eq_zero (R := F),add_zero] at he
    exact h.ne he
  obtain ⟨x,hx⟩ := Algebra.Transcendental.transcendental (R := F) (A := E)
  obtain ⟨d,hd⟩ := coordinates_of_independent
    (algebraicIndependent_iff_transcendental.mpr hx)
  refine ⟨(d 0).restrictScalars k, ?_, fun a ha => (d 0).map_algebraMap ⟨a,ha⟩⟩
  intro he
  have hz : d 0 x = 0 := DFunLike.congr_fun he x
  have ho : d 0 x = 1 := by simpa using hd 0 0
  exact one_ne_zero (ho.symm.trans hz)

variable [Algebra E M]

def ExtendsDerivation (δ : Derivation k E E) (d : Derivation k M M) : Prop :=
  ∀ a : E, d (algebraMap E M a) = algebraMap E M (δ a)

theorem ExtendsDerivation.ne_zero {δ : Derivation k E E} {d : Derivation k M M}
    (h : ExtendsDerivation δ d) (hne : δ ≠ 0) : d ≠ 0 := by
  rintro rfl
  apply hne
  apply Derivation.ext
  intro a
  exact (algebraMap E M).injective ((h a).symm.trans (map_zero _).symm)

theorem ExtendsDerivation.commutes [Algebra.IsSeparable E M]
    {δ : Derivation k E E} {d : Derivation k M M}
    (h : ExtendsDerivation δ d) (σ : M ≃ₐ[E] M) (a : M) :
    σ (d a) = d (σ a) := by
  letI : Differential E := ⟨δ.restrictScalars ℤ⟩
  letI : Differential M := ⟨d.restrictScalars ℤ⟩
  letI : DifferentialAlgebra E M := ⟨h⟩
  exact Differential.algEquiv_deriv' σ a

omit [Algebra k E] in
/-- If d kills the image of E, algebraicity forces d to vanish at the element. -/
theorem kills_algebraic [CharZero E] (d : Derivation k M M)
    (h : ∀ a : E, d (algebraMap E M a) = 0) {z : M} (hz : IsAlgebraic E z) :
    d z = 0 := by
  let d' : Derivation E M M := {
    toFun := d
    map_add' := map_add d
    map_smul' := fun a b => by
      change d (a • b) = a • d b
      rw [Algebra.smul_def, d.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
    map_one_eq_zero' := d.map_one_eq_zero
    leibniz' := d.leibniz }
  exact zero_on_algebraic d' hz

theorem unique_extension [IsScalarTower k E M] [CharZero E] [Algebra.IsAlgebraic E M] (δ : Derivation k E E) :
    ∃! d : Derivation k M M, ExtendsDerivation δ d := by
  obtain ⟨d,h⟩ := extend_algebraic (M := M) δ
  refine ⟨d,h,fun e he => ?_⟩
  apply Derivation.ext
  intro a
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  apply kills_algebraic (E := E) _ _ (Algebra.IsAlgebraic.isAlgebraic a)
  intro x
  rw [Derivation.sub_apply, he x, h x, sub_self]

end Septic
