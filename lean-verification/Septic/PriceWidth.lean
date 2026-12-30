import Septic.PriceDenominators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 58. §2. Пространство над полем координат совпадает с композитом. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical
variable {k M ι J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {U : IntermediateField k M} {x : ι → M}

variable {P : IntermediateField k M}

noncomputable def width (P U : IntermediateField k M) :=
  finrank P (Submodule.span P (U : Set M))

theorem span_product {a b : M} (ha : a ∈ Submodule.span P (U : Set M))
    (hb : b ∈ Submodule.span P (U : Set M)) :
    a * b ∈ Submodule.span P (U : Set M) := by
  let V := Submodule.span P (U : Set M)
  induction ha using Submodule.span_induction with
  | zero => rw [zero_mul];exact V.zero_mem
  | add a c _ _ ha hc => rw [add_mul];exact V.add_mem ha hc
  | smul r a _ ha => rw [smul_mul_assoc];exact V.smul_mem r ha
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span (U.mul_mem ha hb)
    | zero => rw [mul_zero];exact V.zero_mem
    | add b c _ _ hb hc => rw [mul_add];exact V.add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm];exact V.smul_mem r hb

theorem span_join [FiniteDimensional P M] :
    Submodule.span P (U : Set M) = (adjoin P (U : Set M)).toSubalgebra.toSubmodule := by
  let V := Submodule.span P (U : Set M)
  have ho : (1:M) ∈ V := Submodule.subset_span U.one_mem
  refine le_antisymm (Submodule.span_le.mpr (subset_adjoin P _)) ?_
  intro z hz
  change z ∈ adjoin P (U : Set M) at hz
  induction hz using adjoin_induction with
  | mem b hb => exact Submodule.subset_span hb
  | algebraMap a => simpa only [Algebra.smul_def,mul_one] using V.smul_mem a ho
  | add a b _ _ ha hb => exact V.add_mem ha hb
  | mul a b _ _ ha hb => exact span_product ha hb
  | inv a _ ha =>
    by_cases hn : a = 0
    · rw [hn,inv_zero];exact V.zero_mem
    let f : V →ₗ[P] V :=
      { toFun := fun b => ⟨a * b.val,span_product ha b.property⟩
        map_add' := fun b c => Subtype.ext (mul_add a b.val c.val)
        map_smul' := fun r b => Subtype.ext (mul_smul_comm r a b.val) }
    have hi : Function.Injective f := fun b c he =>
      Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val he))
    obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective.mp hi) (⟨1,ho⟩ : V)
    have he : a*b.val = 1 := congrArg Subtype.val hb
    rw [show a⁻¹ = b.val from by rw [← inv_mul_cancel_left₀ hn b.val,he,mul_one]]
    exact b.property

theorem width_degree [FiniteDimensional P M] :
    width P U = finrank P (adjoin P (U : Set M)) := by
  rw [width,span_join]
  rfl

theorem width_dvd [FiniteDimensional P M] : width P U ∣ finrank P M := by
  rw [width_degree]
  exact ⟨_,(finrank_mul_finrank P (adjoin P (U : Set M)) M).symm⟩

theorem width_basis [FiniteDimensional (adjoin k (Set.range x)) M]
    (hi : AlgebraicIndependent k x) (U : IntermediateField k M) :
    ∃ (I : Type) (_ : Fintype I) (y : I → U),
      Fintype.card I = width (adjoin k (Set.range x)) U ∧ FreeAt k x (U.val ∘ y) := by
  let P := adjoin k (Set.range x)
  obtain ⟨s,hs,he,hu⟩ := exists_linearIndependent P (U : Set M)
  letI : Finite s := hu.finite
  letI := Fintype.ofFinite s
  refine ⟨s,inferInstance,fun a => ⟨a.val,hs a.property⟩,?_,free_at hi hu⟩
  have hr : Set.range ((↑) : s → M) = s := Subtype.range_coe
  have hi' := finrank_span_eq_card hu
  rw [hr,he] at hi'
  exact hi'.symm

end Septic.Price
