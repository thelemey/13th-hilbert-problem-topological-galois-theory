import Septic.QuarticMotionBlockSums
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 62. §5. Линейная проекция на блоковые средние. -/
namespace Septic.QuarticMotion
open Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y d : Label → M} {i j : Label}

abbrev Blocks (q : Label → M) := ↥(univ.image q)

def block (q : Label → M) (i : Label) : Blocks q :=
  ⟨q i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

omit [Field M] in
theorem block_onto (q : Label → M) : Function.Surjective (block q) := by
  rintro ⟨a,ha⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨i,rfl⟩

noncomputable def members (q : Label → M) (t : Blocks q) :=
  univ.filter (fun i => q i = t.val)

noncomputable def means (q : Label → M) : (Label → M) →ₗ[M] (Blocks q → M) where
  toFun y t := (∑ i ∈ members q t, y i) / ((members q t).card : M)
  map_add' x y := by ext t; simp [sum_add_distrib,add_div]
  map_smul' a x := by ext t; simp [← mul_sum,mul_div_assoc]

noncomputable def repeatBlocks (q : Label → M) : (Blocks q → M) →ₗ[M] (Label → M) where
  toFun y := y ∘ block q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CharZero M]

theorem members_ne (q : Label → M) (t : Blocks q) : ((members q t).card : M) ≠ 0 := by
  obtain ⟨i,rfl⟩ := block_onto q t
  have hi : i ∈ members q (block q i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i,hi⟩).ne'

theorem means_repeat (q : Label → M) (z : Blocks q → M) : means q (repeatBlocks q z) = z := by
  funext t
  apply (div_eq_iff (members_ne q t)).mpr
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => congrArg z (show block q i = t from
    Subtype.ext (mem_filter.mp hi).2)

theorem zero_means : means q y = 0 ↔ BlockSums q y := by
  constructor
  · intro h a
    by_cases ha : a ∈ univ.image q
    · exact (div_eq_zero_iff.mp (congrFun h ⟨a,ha⟩)).resolve_right (members_ne q _)
    have hh (i : Label) : q i ≠ a := fun e => ha (mem_image.mpr ⟨i,mem_univ _,e⟩)
    simp [hh]
  intro h
  funext t
  change (∑ i ∈ members q t, y i) / _ = 0
  rw [show (∑ i ∈ members q t, y i) = 0 from h t.val,zero_div]

end Septic.QuarticMotion
