import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записка 58. §2. Независимость над полем координат равносильна отсутствию соотношений с полиномиальными коэффициентами. -/
namespace Septic.Price
open MvPolynomial Finset Module IntermediateField
open scoped Classical
variable {k M ι J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {U : IntermediateField k M} {x : ι → M}

theorem denominators (c : J → adjoin k (Set.range x)) :
    ∃ (d : M) (b : J → MvPolynomial ι k), d ≠ 0 ∧ ∀ i, d * (c i).val = aeval x (b i) := by
  have he (i) : ∃ r s : MvPolynomial ι k,
      aeval x s ≠ 0 ∧ aeval x s * (c i).val = aeval x r := by
    obtain ⟨r,s,hs⟩ := (mem_adjoin_range_iff k x _).mp (c i).property
    by_cases h : aeval x s = 0
    · exact ⟨0,1,by simp,by simp [hs,h]⟩
    exact ⟨r,s,h,by rw [hs,mul_div_cancel₀ _ h]⟩
  choose r s hn hr using he
  let d := ∏ j, aeval x (s j)
  refine ⟨d,fun i => (∏ j ∈ univ.erase i, s j) * r i,prod_ne_zero_iff.mpr (fun j _ => hn j),?_⟩
  intro i
  have hd : (∏ j ∈ univ.erase i, aeval x (s j)) * aeval x (s i) = d :=
    prod_erase_mul _ _ (mem_univ i)
  rw [← hd,mul_assoc,hr,map_mul,map_prod]

def FreeAt (k : Type) [Field k] [Algebra k M] (x : ι → M) (u : J → M) : Prop :=
  ∀ c : J → MvPolynomial ι k, ∑ i, aeval x (c i) * u i = 0 → ∀ i, c i = 0

theorem FreeAt.independent {u : J → M} (h : FreeAt k x u) :
    LinearIndependent (adjoin k (Set.range x)) u := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨d,b,hd,hb⟩ := denominators c
  have he : ∑ j, aeval x (b j) * u j = 0 := by
    simp only [← hb,mul_assoc,← mul_sum]
    change d * (∑ j, c j • u j) = 0
    rw [hc,mul_zero]
  have hi := hb i
  rw [h b he,map_zero] at hi
  exact Subtype.ext ((mul_eq_zero.mp hi).resolve_left hd)

theorem free_at {u : J → M} (hi : AlgebraicIndependent k x)
    (hu : LinearIndependent (adjoin k (Set.range x)) u) : FreeAt k x u := by
  intro c hc i
  let P := adjoin k (Set.range x)
  have he (j) : aeval x (c j) ∈ P := by
    have h : aeval x (c j) ∈ Algebra.adjoin k (Set.range x) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨c j,rfl⟩
    exact (show Algebra.adjoin k (Set.range x) ≤ P.toSubalgebra from
      Algebra.adjoin_le (subset_adjoin k _)) h
  let b (j) : P := ⟨_,he j⟩
  apply algebraicIndependent_iff_injective_aeval.mp hi
  rw [map_zero]
  exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp hu b hc i)

end Septic.Price
