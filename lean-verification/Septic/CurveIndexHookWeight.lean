import Septic.CurveIndexHookPaths
import Septic.PriceJMSmall

/-! Записка 04. §6. Дихотомия весов для малых представлений с симметрией относительно знака. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}

variable [CharZero k] [FiniteDimensional k V]

theorem Sufficient.result (he : Sufficient L) (h : Chain s 7) (hr : Realized s)
    (hl : ∀ p ∈ L, Occurs s 7 p)
    (hd : finrank k V < 28) (hf : Reflects s 7) :
    (∃ p, Occurs s 7 p ∧ initial p) ∨ Occurs s 7 hook := by
  rcases he with ⟨p,hp,hp'⟩ | ⟨hb,ht⟩
  · rcases hp' with hw|rfl|⟨i,hi,hi'⟩
    · exact Or.inl ⟨p,hl p hp,hw⟩
    · exact Or.inr (hl _ hp)
    have := List.mem_range.mp hi
    exact ((hl p hp).no_repeat h hr (by omega : i+2 < 7) hi').elim
  have he' : ∀ p ∈ doubled L, Occurs s 7 p := by
    intro p hp
    rcases List.mem_append.mp hp with hm|hm
    · exact hl p hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact hf _ (hl _ hq)
  have hw := width he' ht
  simp only [doubled,List.length_append,List.length_map] at hw
  omega

theorem hook_or_initial [IsAlgClosed k] [Nontrivial V] (h : Chain s 7) (hr : Realized s)
    (hd : finrank k V < 28) (hf : Reflects s 7) :
    (∃ p, Occurs s 7 p ∧ initial p) ∨ Occurs s 7 hook := by
  obtain ⟨z,hz,hg⟩ := h.descending hr
  have hs := hz.seed h hr hg le_rfl
  rw [← all_paths] at hs
  obtain ⟨⟨p,t⟩,ht,hp⟩ := List.mem_map.mp hs
  change p = word 7 z at hp
  subst p
  exact Sufficient.result (valid_paths _ ht) h hr
    (hz.occurs.paths h t (by simp [hz.occurs])) hd hf

end Septic.CurveIndex
