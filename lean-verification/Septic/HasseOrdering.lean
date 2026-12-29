import Septic.HasseSmooth

/-! Записка 55. §2. Ограничение на совпадения справедливо в любой нумерации корней специализированной септики. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] [CharP k 17] [IsAlgClosed k]
    {a b : k} {u : Label → k}

open Ninety

omit [CharP k 17] [IsAlgClosed k] in
theorem repeated_eq (he : sevenPolynomial u = family a) (hr : (repeated a u).card ≤ 2)
    (hb : 1 < (family a).rootMultiplicity b) :
    univ.filter (fun i => u i = b) = repeated a u := by
  apply eq_of_subset_of_card_le
  · intro r hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rwa [(mem_filter.mp hr).2]
  rw [fiber_card,he]
  omega

theorem at_most_one {c : k} (hb : 1 < (family a).rootMultiplicity b)
    (hc : 1 < (family a).rootMultiplicity c) : b = c := by
  obtain ⟨L,t,z,_,m⟩ := model k
  letI := charP_of_injective_algebraMap' k L 17
  obtain ⟨w,hv⟩ := place_exists m.properties.1 m.trans a
  obtain ⟨u,hu,he⟩ := reduction m.roots m.properties.1 hv
  have hr := m.repeated_bound hv hu
  have hh : 1 < (univ.filter fun r => u r = b).card := by rw [fiber_card,he];exact hb
  obtain ⟨i,hi,_⟩ := one_lt_card.mp hh
  have hu' := (mem_filter.mp hi).2
  rw [repeated_eq he hr hb,← repeated_eq he hr hc] at hi
  exact hu'.symm.trans (mem_filter.mp hi).2

variable {i j : Label}

omit [CharP k 17] [IsAlgClosed k] in
theorem repeat_of_eq (he : sevenPolynomial u = family a) (hij : i ≠ j) (hh : u i = u j) :
    1 < (family a).rootMultiplicity (u i) := by
  rw [← he,← fiber_card]
  exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,j,
    mem_filter.mpr ⟨mem_univ _,hh.symm⟩,hij⟩

theorem isolated (he : sevenPolynomial u = family a) (hij : i ≠ j) (hh : u i = u j) :
    ft a (u i) ≠ 0 ∧ ∀ l, l ≠ i → l ≠ j → ∀ r, r ≠ l → u l ≠ u r := by
  have hm := repeat_of_eq he hij hh
  have hm' := (critical hm).2.1
  constructor
  · have hn : family a ≠ 0 := (monic_septic _ _ _).ne_zero
    obtain ⟨hp,hq⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp hm
    simp only [IsRoot,family,← coe_aeval_eq_eval,eval_septic,eval_septic_derivative] at hp hq
    exact (affine_regular hp).resolve_left (not_not.mpr hq)
  have hc : ({i,j} : Finset Label) = univ.filter (fun r => u r = u i) := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hh]
    rw [fiber_card,he,hm']
    simp [hij]
  intro l hi hj r hr h
  have hg := at_most_one (repeat_of_eq he hr.symm h) hm
  have hl : l ∈ ({i,j} : Finset Label) := by rw [hc];exact mem_filter.mpr ⟨mem_univ _,hg⟩
  simp [hi,hj] at hl

end Septic.HasseWitt
