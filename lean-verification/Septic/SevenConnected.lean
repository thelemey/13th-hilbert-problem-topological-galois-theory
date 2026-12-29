import Septic.SevenMaps
import Mathlib.Topology.Separation.Connected

/-! Записка 49, §§6–7. Условие на все ненулевые кратные
сводится к непостоянству суммы и хотя бы одной разности.
Топологическая группа не требуется, достаточно непрерывности
двух указанных отображений в T₁-пространство. -/
namespace Septic.SevenRelations
variable {X G : Type*} [AddCommGroup G]
    [TopologicalSpace X] [PreconnectedSpace X] [TopologicalSpace G] [T1Space G]

theorem moving_of_nonconstant
    (hf : ∀ (n : ℤ), n ≠ 0 → ∀ z : G, {w : G | n • w = z}.Finite)
    {f : X → G} (hc : Continuous f) (hn : ∃ p q, f p ≠ f q) : Moving f := by
  obtain ⟨p,q,hpq⟩ := hn
  have hi := (isPreconnected_range hc).infinite_of_nontrivial
    ⟨f p,Set.mem_range_self p,f q,Set.mem_range_self q,hpq⟩
  intro n h
  by_contra! hz
  apply hi
  apply (hf n h (n • f p)).subset
  rintro w ⟨x,rfl⟩
  exact hz x p

theorem independent_on_curve {P : Label → X → G} (h : Transports P)
    (hf : ∀ (n : ℤ), n ≠ 0 → ∀ z : G, {w : G | n • w = z}.Finite)
    (hd : ∃ a b, Continuous (P a - P b) ∧ ∃ p q, (P a-P b) p ≠ (P a-P b) q)
    (hs : Continuous (∑ i, P i)) (hn : ∃ p q, (∑ i, P i) p ≠ (∑ i, P i) q)
    (c : Label → ℤ) (z : G) (hc : ∀ p, ∑ i, c i • P i p = z) : ∀ i, c i = 0 := by
  obtain ⟨a,b,hd,he⟩ := hd
  exact no_constant_relation h ⟨a,b,moving_of_nonconstant hf hd he⟩
    (moving_of_nonconstant hf hs hn) c z hc

end Septic.SevenRelations
