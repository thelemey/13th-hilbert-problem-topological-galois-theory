import Septic.TorusRoute

/-! Записка 57. §5. Объединение полей конечных башен и сведение конечного семейства к одной башне. -/
namespace Septic.Torus
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {A B D E F K L : IntermediateField k Ω} {n m d : ℕ} {u v : List ℕ}

theorem Bounded.refl (K : IntermediateField k Ω) (d : ℕ) : Bounded K K d :=
  ⟨[],by simp,.nil _⟩

theorem Bounded.le (h : Bounded K E d) : K ≤ E := by
  obtain ⟨_,_,a⟩ := h
  exact a.le

theorem Bounded.trans (h : Bounded K E d) (h' : Bounded E F d) : Bounded K F d := by
  obtain ⟨u,hu,a⟩ := h
  obtain ⟨v,hv,b⟩ := h'
  exact ⟨u ++ v,fun i hi => (List.mem_append.mp hi).elim (hu i) (hv i),a.trans b⟩

theorem Bounded.rebase (h : Bounded K E d) (hf : K ≤ F) : Bounded F (F ⊔ E) d := by
  obtain ⟨u,hu,a⟩ := h
  have hh := a.rebase F
  rw [sup_eq_left.mpr hf] at hh
  exact ⟨u,hu,hh⟩

theorem Bounded.sup (h : Bounded K E d) (h' : Bounded K F d) : Bounded K (E ⊔ F) d :=
  h.trans (h'.rebase h.le)

def closure (K : IntermediateField k Ω) (d : ℕ) : IntermediateField k Ω where
  carrier := {x | ∃ E, Bounded K E d ∧ x ∈ E}
  add_mem' := by
    rintro a b ⟨E,hE,ha⟩ ⟨F,hF,hb⟩
    exact ⟨E ⊔ F,hE.sup hF,add_mem ((show E ≤ E ⊔ F from le_sup_left) ha)
      ((show F ≤ E ⊔ F from le_sup_right) hb)⟩
  mul_mem' := by
    rintro a b ⟨E,hE,ha⟩ ⟨F,hF,hb⟩
    exact ⟨E ⊔ F,hE.sup hF,mul_mem ((show E ≤ E ⊔ F from le_sup_left) ha)
      ((show F ≤ E ⊔ F from le_sup_right) hb)⟩
  inv_mem' := by
    rintro a ⟨E,hE,ha⟩
    exact ⟨E,hE,inv_mem ha⟩
  algebraMap_mem' := fun a => ⟨K,.refl _ _,K.algebraMap_mem a⟩

theorem mem_closure {x : Ω} : x ∈ closure K d ↔ ∃ E, Bounded K E d ∧ x ∈ E := Iff.rfl

theorem Bounded.inside (h : Bounded K E d) : E ≤ closure K d :=
  fun _ ha => ⟨E,h,ha⟩

theorem finite_inside {s : Set Ω} (hs : s.Finite) (h : s ⊆ closure K d) :
    ∃ E, Bounded K E d ∧ s ⊆ E := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨K,.refl _ _,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨F,hF,ha⟩ := mem_closure.mp (h (Set.mem_insert _ _))
    obtain ⟨E,hE,he⟩ := ih ((Set.subset_insert _ _).trans h)
    exact ⟨E ⊔ F,hE.sup hF,Set.insert_subset ((show F ≤ E ⊔ F from le_sup_right) ha)
      (fun _ hx => (show E ≤ E ⊔ F from le_sup_left) (he hx))⟩

theorem closure_iff {L : IntermediateField K Ω} [FiniteDimensional K L] :
    L.restrictScalars k ≤ closure K d ↔ ∃ E, Bounded K E d ∧ L.restrictScalars k ≤ E := by
  constructor
  · intro h
    obtain ⟨t,ht,ht'⟩ := fg_def.mp (fg_of_noetherian (⊤ : IntermediateField K L))
    let s := Subtype.val '' t
    have hs : s.Finite := ht.image _
    have he : adjoin K s = L := by
      unfold s
      rw [← lift_adjoin,ht',lift_top]
    have hu : s ⊆ closure K d := fun z hz => h (show z ∈ L by rw [← he];exact subset_adjoin K s hz)
    obtain ⟨E,hE,hi⟩ := finite_inside hs hu
    refine ⟨E,hE,?_⟩
    rw [← he,restrictScalars_adjoin_eq_sup]
    exact sup_le hE.le (adjoin_le_iff.mpr hi)
  rintro ⟨E,hE,hi⟩
  exact hi.trans hE.inside

theorem closure_two {L : IntermediateField K Ω} [FiniteDimensional K L] :
    SolvableByTower K L ↔ L.restrictScalars k ≤ closure K 2 := by
  simp only [SolvableByTower,closure_iff,bounded_two]

end Septic.Torus
