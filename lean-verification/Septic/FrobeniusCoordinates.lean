import Septic.FrobeniusCubic
import Septic.FrobeniusSwap

/-! Записка 54. §4. Упорядоченная пара и точка кубики порождают одно и то же поле. Симметричное подполе порождено абсциссой. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
open IntermediateField
open scoped IntermediateField
variable {k : Type} [Field k] [Algebra k R] {K : IntermediateField k R}

omit [CharP R 17] in
theorem map_coord {S : Type} [Field S] (f : R →+* S) (u v : R) :
    f (coord u v) = coord (f u) (f v) := by
  simp only [coord,bottomCubic,topCubic,map_div₀,map_add,map_sub,map_mul,map_pow,map_ofNat]

omit [CharP R 17] in
theorem coord_mem (hu : u ∈ K) (hv : v ∈ K) : coord u v ∈ K := by
  exact (coord (⟨u,hu⟩ : K) ⟨v,hv⟩).property

omit [CharP R 17] in
theorem denom_mem (ht : t ∈ K) : denom t ∈ K := (denom (⟨t,ht⟩ : K)).property

omit [CharP R 17] in
theorem numer_mem (ht : t ∈ K) : sumNumer t ∈ K := (sumNumer (⟨t,ht⟩ : K)).property

omit [CharP R 17] in
theorem prod_mem (ht : t ∈ K) : prodNumer t ∈ K := (prodNumer (⟨t,ht⟩ : K)).property

omit [CharP R 17] in
theorem ordered_le : ordered k y z ≤ K ↔ y ∈ K ∧ z ∈ K := by
  rw [ordered,adjoin_le_iff,Set.insert_subset_iff,Set.singleton_subset_iff]
  rfl

variable (k)
    (hn : y ≠ z) (hf : Ninety.f 14 y = Ninety.f 14 z)
    (h₀ : y+z ≠ 0) (h₁ : y+z ≠ 1) (h₃ : y+z ≠ 3)
include hn hf h₀ h₁ h₃

theorem unordered_rational :
    unordered k y z = k⟮coord (y+z) (y*z)⟯ := by
  let t := coord (y+z) (y*z)
  let A := k⟮t⟯
  have ht : t ∈ A := mem_adjoin_simple_self k t
  have he := on_sextic hn hf
  have hd : denom t ≠ 0 := denom_ne he h₀ h₁ h₃
  have hu : y+z = sumNumer t / denom t := (eq_div_iff hd).mpr (sum_coord he h₀ h₁ h₃)
  have hv : y*z = prodNumer t / denom t ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hd)).mpr (prod_coord he h₀ h₁ h₃)
  refine le_antisymm (ordered_le.mpr ⟨?_,?_⟩) (adjoin_simple_le_iff.mpr ?_)
  · exact Eq.mpr (congrArg (fun r => r ∈ A) hu) <| A.div_mem (numer_mem ht) (denom_mem ht)
  · exact Eq.mpr (congrArg (fun r => r ∈ A) hv) <| A.div_mem (prod_mem ht) (pow_mem (denom_mem ht) 2)
  · exact coord_mem (subset_adjoin k _ (by simp)) (subset_adjoin k _ (by simp))

theorem pair_field :
    ordered k y z = ordered k (coord (y+z) (y*z)) (ordinate y z) := by
  let t := coord (y+z) (y*z)
  let w := ordinate y z
  let A := ordered k t w
  let B := ordered k y z
  obtain ⟨ht,hw⟩ := (ordered_le (K:=A) (y:=t) (z:=w)).mp le_rfl
  obtain ⟨hy,hz⟩ := (ordered_le (K:=B) (y:=y) (z:=z)).mp le_rfl
  have h₂ : (2:R) ∈ A := by exact_mod_cast A.natCast_mem 2
  have hd := A.mul_mem h₂ (denom_mem ht)
  obtain ⟨_,_,_,_,hu,hv⟩ := cubic_pair hn hf h₀ h₁ h₃
  have h : t ∈ B := coord_mem (B.add_mem hy hz) (B.mul_mem hy hz)
  refine le_antisymm (ordered_le.mpr ⟨?_,?_⟩) (ordered_le.mpr ⟨h,?_⟩)
  · exact Eq.mpr (congrArg (fun r => r ∈ A) hu) <| A.div_mem (A.add_mem (numer_mem ht) (A.mul_mem ht hw)) hd
  · exact Eq.mpr (congrArg (fun r => r ∈ A) hv) <| A.div_mem (A.sub_mem (numer_mem ht) (A.mul_mem ht hw)) hd
  · exact B.div_mem (B.mul_mem (B.sub_mem hy hz) (denom_mem h)) h

end Septic.Frobenius
