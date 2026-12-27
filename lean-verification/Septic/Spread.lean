import Septic.SubfieldFG
import Mathlib.Tactic.Ring

/-! Записка 39, §§2–3. Переход от координатного кольца над полем
функций к кольцу конечного типа над базой с тем же общим слоем. -/
namespace Septic
open scoped nonZeroDivisors

variable {S C R : Type} [CommRing S] [IsDomain S] [Field C] [CommRing R]
    [Algebra S C] [IsFractionRing S C] [Algebra C R] [Algebra S R] [IsScalarTower S C R]

def Clears (T : Subalgebra S R) (x : R) : Prop :=
  ∃ b : S, b ≠ 0 ∧ x * algebraMap S R b ∈ T

variable (C) in
theorem clears_scalar (T : Subalgebra S R) (c : C) : Clears T (algebraMap C R c) := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A := S) c
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hn' := (map_ne_zero_iff _ (IsFractionRing.injective S C)).mpr hn
  refine ⟨b,hn,?_⟩
  rw [IsScalarTower.algebraMap_apply S C R, ← map_mul, ← (div_eq_iff hn').mp he,
    ← IsScalarTower.algebraMap_apply]
  exact T.algebraMap_mem a

theorem clears_add {T : Subalgebra S R} {x y : R}
    (hx : Clears T x) (hy : Clears T y) : Clears T (x+y) := by
  obtain ⟨a,ha,hm⟩ := hx
  obtain ⟨b,hb,hn⟩ := hy
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  rw [map_mul,add_mul,← mul_assoc, mul_comm (algebraMap S R a),← mul_assoc y]
  exact T.add_mem (T.mul_mem hm (T.algebraMap_mem b)) (T.mul_mem hn (T.algebraMap_mem a))

theorem clears_mul {T : Subalgebra S R} {x y : R}
    (hx : Clears T x) (hy : Clears T y) : Clears T (x*y) := by
  obtain ⟨a,ha,hm⟩ := hx
  obtain ⟨b,hb,hn⟩ := hy
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  rw [map_mul,mul_mul_mul_comm]
  exact T.mul_mem hm hn

variable (C) in
include C in
theorem localization_of_clears (T : Subalgebra S R) (h : ∀ x : R, Clears T x) :
    IsLocalization (Algebra.algebraMapSubmonoid T S⁰) R := by
  constructor
  · rintro ⟨_,b,hb,rfl⟩
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply S C R]
    exact (IsLocalization.map_units C (⟨b,hb⟩ : S⁰)).map (algebraMap C R)
  · intro x
    obtain ⟨b,hb,hm⟩ := h x
    exact ⟨(⟨_,hm⟩,⟨algebraMap S T b,b,mem_nonZeroDivisors_iff_ne_zero.mpr hb,rfl⟩),rfl⟩
  · intro a b hab
    obtain rfl : a = b := Subtype.ext hab
    exact ⟨1,rfl⟩

variable (S C R) in
include C in
theorem spread [Algebra.FiniteType C R] :
    ∃ T : Subalgebra S R, Algebra.FiniteType S T ∧
      IsLocalization (Algebra.algebraMapSubmonoid T S⁰) R := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := C) (A := R)
  let T := Algebra.adjoin S (s : Set R)
  refine ⟨T,Algebra.FiniteType.adjoin_of_finite s.finite_toSet,localization_of_clears C T ?_⟩
  intro x
  have hx : x ∈ Algebra.adjoin C (s : Set R) := by rw [hs]; trivial
  apply Algebra.adjoin_induction (p := fun z _ => Clears T z) _ _ _ _ hx
  · intro a ha
    exact ⟨1,one_ne_zero,by rw [map_one,mul_one]; exact Algebra.subset_adjoin ha⟩
  · exact clears_scalar C T
  · exact fun _ _ _ _ => clears_add
  · exact fun _ _ _ _ => clears_mul

end Septic
