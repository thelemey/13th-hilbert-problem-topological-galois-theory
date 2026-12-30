import Septic.TorusProfile

/-! Записка 57. §3. Явное поле параметров после присоединения выбранного набора корней. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable {E F : IntermediateField k Ω} {d : ℕ} [CharZero Ω]
variable {d' : ℕ}

include hi hy

omit [CharZero Ω] in
theorem unused_params (he : generated k x ≤ E) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, y i ∈ E) (hd : (univ \ s).card ≤ d) :
    ∃ (D : IntermediateField k E) (c : Fin n → E) (w : Fin n → Ω),
      Algebra.trdeg k D ≤ d ∧ (∀ i, ∃ a : D, w i ^ 2 = algebraMap D Ω a) ∧
      (∀ i, w i ≠ 0) ∧ ∀ i, algebraMap E Ω (c i) * w i = y i := by
  let t := univ \ s
  let z (i : t) : E := ⟨x i,he (inside k x i).property⟩
  let D := adjoin k (Set.range z)
  let c (i) : E := if h : i ∈ s then ⟨y i,hs i h⟩ else 1
  let w (i) := if i ∈ s then (1:Ω) else y i
  refine ⟨D,c,w,?_,?_,?_,?_⟩
  · have hh := trdeg_generators k z
    rw [Cardinal.mk_fintype,Fintype.card_coe] at hh
    exact hh.trans (by exact_mod_cast hd)
  · intro i
    by_cases h : i ∈ s
    · exact ⟨1,by simp [w,h]⟩
    let j : t := ⟨i,mem_sdiff.mpr ⟨mem_univ i,h⟩⟩
    refine ⟨⟨z j,subset_adjoin k _ (Set.mem_range_self j)⟩,?_⟩
    rw [show w i = y i from if_neg h,hy]
    rfl
  · intro i
    unfold w
    split
    · exact one_ne_zero
    exact radical_ne hi hy i
  intro i
  by_cases h : i ∈ s
  · rw [show w i = 1 from if_pos h,mul_one,show c i = ⟨y i,hs i h⟩ from dif_pos h]
    rfl
  rw [show w i = y i from if_neg h,show c i = 1 from dif_neg h,map_one,one_mul]

open Descent

omit hi [CharZero Ω] in
theorem choose_base (d : ℕ) :
    ∃ (E : IntermediateField k Ω) (s : Finset (Fin n)), generated k x ≤ E ∧
      0 < extensionDegree (generated k x) E ∧ extensionDegree (generated k x) E ≤ 2^(n-d) ∧
      (∀ i ∈ s, y i ∈ E) ∧ (univ \ s).card ≤ d := by
  let K := generated k x
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show n-d ≤ (univ : Finset (Fin n)).card by simp)
  let A := adjoin K (y '' (s : Set (Fin n)))
  obtain ⟨hf,hu⟩ := radical_bound_finset (F:=K) (a:=inside k x) (x:=y) hy s
  rw [hs] at hu
  refine ⟨A.restrictScalars k,s,fun a ha => A.algebraMap_mem (⟨a,ha⟩ : K),?_,?_,
    fun i his => subset_adjoin K _ ⟨i,his,rfl⟩,?_⟩
  · rw [degree_restrict];exact Module.finrank_pos
  · rw [degree_restrict];exact hu
  rw [card_sdiff_of_subset (subset_univ _),hs,card_univ,Fintype.card_fin]
  omega

end Septic.Torus
