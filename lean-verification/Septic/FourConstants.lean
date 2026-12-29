import Septic.MarkedLimit
import Septic.FourSpeeds
import Septic.FixedPointsVelocity

/-! Записка 51. Четыре конечных значения нормированной семёрки алгебраичны над основным полем. -/
namespace Septic.Parameters
open Finset
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {X : Label → M} {i j : Label} {S : Finset (Option M)} [CharZero M]
    (h : Hamilton X) (hp : ∏ i, X i = -1)
    (hs : S.card ≤ 4) (hx : ∀ i, some (X i) ∈ S)
include h hp hs hx

theorem four_cover (i : Label) : ∃ a b c : M, X i ≠ a ∧ X i ≠ b ∧ X i ≠ c ∧
    S = {some c,some b,some a,some (X i)} := by
  have hn := prod_ne_zero_iff.mp
    (show (∏ j, X j) ≠ 0 by rw [hp];simp) i (mem_univ i)
  obtain ⟨j,l,r,hj,hl,hlj,hr,hrj,hrl⟩ := h.four hn
  refine ⟨X j,X l,X r,hj.symm,hl.symm,hr.symm,Eq.symm ?_⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> apply hx
  simpa [hj,hl,hlj,hr,hrj,hrl] using hs

theorem four_algebraic (F : Type) [Field F] [Algebra F M] (i : Label) :
    IsAlgebraic F (X i) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := four_cover h hp hs hx i
  apply algebraic_of_all_derivations
  intro d
  let f (z : M) := (z-a)*(z-b)*(z-c)*(d z / z)
  have hz : ∑ j, f (X j) = 0 := speeds_sum d h hp a b c
  let s := univ.filter (fun j => X j = X i)
  have hn : 0 < s.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hu : ∑ j ∈ s, f (X j) = (s.card : M)*f (X i) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun j hj => congrArg f (mem_filter.mp hj).2
  have ht : ∑ j ∈ sᶜ, f (X j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hh := hx j
    simp only [he,mem_insert,mem_singleton,Option.some.injEq] at hh
    rcases hh with hj'|hj'|hj'|hj'
    · simp [f,hj']
    · simp [f,hj']
    · simp [f,hj']
    exact (mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,hj'⟩)).elim
  rw [← sum_add_sum_compl s,hu,ht,add_zero] at hz
  have he' := (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  have hf := (mul_eq_zero.mp he').resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc))
  exact (div_eq_zero_iff.mp hf).resolve_right (prod_ne_zero_iff.mp
    (show (∏ j, X j) ≠ 0 by rw [hp];simp) i (mem_univ i))

theorem four_rigid (F : Type) [Field F] [Algebra F M] (z : Option M) (hz : z ∈ S) :
    ∃ a : M, z = some a ∧ IsAlgebraic F a := by
  have hi : univ.image (some ∘ X) = S := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hx i)
    exact hs.trans (by
      have hh := Hamilton.image_bound h ⟨0,prod_ne_zero_iff.mp
        (show (∏ j, X j) ≠ 0 by rw [hp];simp) 0 (mem_univ _)⟩ (univ.image X)
        (fun j => mem_image_of_mem X (mem_univ j))
      have h' := card_image_of_injective (univ.image X) (f:=@some M)
        (fun _ _ h => Option.some.inj h)
      rw [image_image] at h'
      exact hh.trans h'.ge)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (hi.symm ▸ hz : z ∈ univ.image (some ∘ X))
  exact ⟨_,rfl,four_algebraic h hp hs hx F j⟩

end Septic.Parameters
