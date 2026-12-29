import Septic.PlacePole
import Septic.HamiltonFour

/-! Записка 51. Одна исключительная метка для ультраметрических порядков с постоянными двойными отношениями. -/
namespace Septic.Parameters
open Finset
open scoped Classical

structure Contacts (f : Label → Label → ℤ) : Prop where
  symm : ∀ i j, f i j = f j i
  nonneg : ∀ i j, i ≠ j → 0 ≤ f i j
  tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → min (f i k) (f j k) ≤ f i j
  cross : ∀ i j k l, i ≠ j → k ≠ l → i ≠ l → k ≠ j →
    f i j + f k l = f i l + f k j

structure Pattern (f : Label → Label → ℤ) (e : Label) (m : ℤ) : Prop where
  nonneg : 0 ≤ m
  le : ∀ i j, i ≠ j → f i j ≤ m
  common : ∀ i j, i ≠ j → i ≠ e → j ≠ e → f i j = m
  same : ∀ i j, i ≠ e → j ≠ e → f e i = f e j

theorem Contacts.pattern {f : Label → Label → ℤ} (h : Contacts f) :
    ∃ e m, Pattern f e m := by
  let S := (univ : Finset Label).offDiag
  have hn : S.Nonempty := ⟨(0,1),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,by decide⟩⟩
  obtain ⟨⟨a,b⟩,hab,hh⟩ := exists_max_image S (fun z => f z.1 z.2) hn
  have ha : a ≠ b := (mem_offDiag.mp hab).2.2
  let m := f a b
  have hm : 0 ≤ m := h.nonneg _ _ ha
  have ht (i j) (hij : i ≠ j) : f i j ≤ m :=
    hh (i,j) (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hij⟩)
  have he (i) (hi : i ≠ a) (hj : i ≠ b) : f i b = f i a := by
    have hu := h.tri i a b hi hj ha
    have hv := h.tri i b a hj hi ha.symm
    rw [h.symm b a] at hv
    rw [min_eq_left (ht i b hj)] at hu
    rw [min_eq_left (ht i a hi)] at hv
    exact hu.antisymm hv
  obtain ⟨e,he',hu⟩ : ∃ e, e ≠ a ∧ ∀ i, i ≠ e → i ≠ a → f i a = m := by
    by_cases hz : ∀ i, i ≠ a → f i a = m
    · exact ⟨b,ha.symm,fun i _ => hz i⟩
    push Not at hz
    obtain ⟨e,he',hs⟩ := hz
    refine ⟨e,he',fun i hi hi' => ?_⟩
    by_cases hib : i = b
    · subst i; exact h.symm _ _
    have heb : e ≠ b := by rintro rfl; exact hs (h.symm _ _)
    have hv := h.cross e i a b hi.symm ha heb hi'.symm
    rw [he e he' heb,h.symm a i] at hv
    have hw := h.tri e i a hi.symm he' hi'
    have hz' := ht i a hi'
    have hh' := ht e a he'
    change f e i + m = f e a + f i a at hv
    rcases le_total (f e a) (f i a) with h'|h'
    · rw [min_eq_left h'] at hw
      omega
    rw [min_eq_right h'] at hw
    omega
  have ho (i j) (hij : i ≠ j) (hi : i ≠ e) (hj : j ≠ e) : f i j = m := by
    by_cases hi' : i = a
    · subst i; rw [h.symm]; exact hu j hj hij.symm
    by_cases hj' : j = a
    · subst j; exact hu i hi hi'
    have hh' := h.tri i j a hij hi' hj'
    rw [hu i hi hi',hu j hj hj',min_self] at hh'
    exact (ht i j hij).antisymm hh'
  refine ⟨e,m,hm,ht,ho,fun i j hi hj => ?_⟩
  by_cases hij : i = j
  · rw [hij]
  have hij : i ≠ j := hij
  have hv := h.tri e i j hi.symm hj.symm hij
  have hw := h.tri e j i hj.symm hi.symm hij.symm
  rw [ho i j hij hi hj,min_eq_left (ht e j hj.symm)] at hv
  rw [ho j i hij.symm hj hi,min_eq_left (ht e i hi.symm)] at hw
  exact hw.antisymm hv

end Septic.Parameters
