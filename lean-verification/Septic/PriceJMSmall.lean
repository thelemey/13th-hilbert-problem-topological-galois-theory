import Septic.PriceJMWidth
import Septic.PriceJMCertificate

/-! Записка 58. §8. Малый размер вынуждает тривиальный или знаковый вектор на первых шести буквах. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}
variable {z : ℕ → ℤ}
variable {p : List ℤ} {L : List (List ℤ)}

variable [CharZero k] [FiniteDimensional k V]

theorem Enough.result (he : Enough L) (h : Chain s 7) (hr : Realized s)
    (hl : ∀ p ∈ L, Occurs s 7 p)
    (hd : finrank k V < 14 ∨ (finrank k V < 19 ∧ Reflects s 7)) :
    ∃ p, Occurs s 7 p ∧ initial p := by
  rcases he with ⟨p,hp,hp'⟩ | ⟨hb,hu,ht⟩
  · rcases hp' with hw|⟨i,hi,hi'⟩
    · exact ⟨p,hl p hp,hw⟩
    have := List.mem_range.mp hi
    exact ((hl p hp).no_repeat h hr (by omega : i+2 < 7) hi').elim
  have hw := width hl hu
  obtain ⟨hd,hf⟩ := hd.resolve_left (by omega)
  have he' : ∀ p ∈ doubled L, Occurs s 7 p := by
    intro p hp
    rcases List.mem_append.mp hp with hm|hm
    · exact hl p hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact hf _ (hl _ hq)
  have hw' := width he' (ht.resolve_left (by omega))
  simp only [doubled,List.length_append,List.length_map] at hw'
  omega

theorem Chain.small [IsAlgClosed k] [Nontrivial V] (h : Chain s 7) (hr : Realized s)
    (hd : finrank k V < 14 ∨ (finrank k V < 19 ∧ Reflects s 7)) :
    ∃ p, Occurs s 7 p ∧ initial p := by
  obtain ⟨z,hz,hg⟩ := h.descending hr
  obtain ⟨t,ht⟩ := reach (hz.seed h hr hg le_rfl)
  exact ht.result h hr (hz.occurs.paths h t (by simp [hz.occurs])) hd

end JM

end Septic.Price
