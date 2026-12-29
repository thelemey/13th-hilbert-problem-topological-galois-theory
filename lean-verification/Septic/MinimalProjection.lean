import Septic.ClassRelations
import Mathlib.Algebra.BigOperators.Pi

/-! Записка 49, §7. Собственная подгруппа конечного произведения
не заполняет некоторую минимальную проекцию. После удаления одной
координаты из этой проекции можно задать любые значения. -/
namespace Septic.Density
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]

noncomputable def axisHom (A : ι → Type) [∀ i, AddCommGroup (A i)] (i : ι) :
    A i →+ ((j : ι) → A j) where
  toFun := Pi.single i
  map_zero' := by simp
  map_add' _ _ := by simp [Pi.single_add]

def fills (H : AddSubgroup ((i : ι) → A i)) (s : Finset ι) : Prop :=
  ∀ x : (i : ι) → A i, ∃ y ∈ H, ∀ i ∈ s, y i = x i

theorem minimal (H : AddSubgroup ((i : ι) → A i)) (h : H ≠ ⊤) :
    ∃ (s : Finset ι) (j : ι), ¬ fills H s ∧ j ∈ s ∧ fills H (s.erase j) := by
  have hn : ¬ fills H univ := by
    intro ht
    apply h
    apply top_unique
    intro x _
    obtain ⟨y,hy,he⟩ := ht x
    exact (show y = x from funext fun i => he i (mem_univ _)) ▸ hy
  let S := univ.filter (fun s : Finset ι => ¬ fills H s)
  obtain ⟨s,hs,hm⟩ := exists_min_image S card
    (show S.Nonempty from ⟨univ,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  have he := (mem_filter.mp hs).2
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show s ≠ ∅ by
    rintro rfl
    exact he fun x => ⟨0,H.zero_mem,by simp⟩)
  refine ⟨s,j,he,hj,?_⟩
  by_contra ht
  exact (card_erase_lt_of_mem hj).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,ht⟩))

def projected (H : AddSubgroup ((i : ι) → A i)) (s : Finset ι) :
    AddSubgroup ((i : ι) → A i) where
  carrier := {x | ∃ y ∈ H, ∀ i ∈ s, y i = x i}
  zero_mem' := ⟨0,H.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact ⟨u+v,H.add_mem hu hv,fun i hi => by rw [Pi.add_apply,Pi.add_apply,he i hi,hf i hi]⟩
  neg_mem' := by
    rintro _ ⟨u,hu,he⟩
    exact ⟨-u,H.neg_mem hu,fun i hi => by rw [Pi.neg_apply,Pi.neg_apply,he i hi]⟩

omit [Fintype ι] in
theorem complete_one {H : AddSubgroup ((i : ι) → A i)} {s : Finset ι} {j : ι}
    (h : fills H (s.erase j)) (x : (i : ι) → A i) :
    ∃ y, x - axisHom A j y ∈ projected H s := by
  obtain ⟨u,hu,he⟩ := h x
  refine ⟨x j-u j,u,hu,?_⟩
  intro i hi
  by_cases hn : i = j
  · subst i
    simp [axisHom]
  · simpa [axisHom,hn] using he i (mem_erase.mpr ⟨hn,hi⟩)

theorem detect {V B D : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup D]
    (H : AddSubgroup V) (l : B →+ V) (d : B →+ D)
    (he : ∀ x, ∃ y, x - l y ∈ H) (hk : ∀ y, l y ∈ H ↔ d y = 0) :
    ∃ f : V →+ D, ∀ x y, (f x = d y ↔ x-l y ∈ H) := by
  choose b hb using he
  have hh (x y) : d (b x) = d y ↔ x-l y ∈ H := by
    have hu := hk (b x-y)
    rw [map_sub,map_sub,sub_eq_zero] at hu
    rw [← hu]
    constructor
    · intro hn
      simpa using H.add_mem (hb x) hn
    · intro hn
      simpa using H.sub_mem hn (hb x)
  refine ⟨{ toFun := fun x => d (b x)
            map_zero' := by rw [← map_zero d,hh,map_zero,sub_zero]; exact H.zero_mem
            map_add' := fun x y => by
              rw [← map_add,hh,map_add,add_sub_add_comm]
              exact H.add_mem (hb x) (hb y) }, hh⟩

end Septic.Density
