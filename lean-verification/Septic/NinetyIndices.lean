import Septic.NinetyFiniteInertia

/-! Записка 52. Индексы в конечных слоях накрытия степени 2520. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)

include m

theorem Model.index_four (hs : Value w s 0) : Nat.card (inertia k⟮s⟯ w) = 4 := by
  obtain ⟨h₀,h₁,hl⟩ := m.parameter.zero_fiber
  refine m.branch_index hs ?_ ⟨0,by simp [f],h₀⟩
  intro b hb
  rcases zero_set.mp hb with rfl|rfl|rfl
  · rw [h₀]
  · rw [h₁]; decide
  · rw [hl]; decide

theorem Model.index_two (hs : Value w s (branch l)) : Nat.card (inertia k⟮s⟯ w) = 2 := by
  obtain ⟨x,y,hp⟩ := m.parameter.pair
  obtain ⟨hx,hy,hz⟩ := m.parameter.second_fiber hp
  have he := m.parameter.common ((hp.roots x).mpr (.inl rfl))
  refine m.branch_index hs ?_ ⟨x,he,hx⟩
  intro b hb
  by_cases hu : b = x
  · rw [hu,hx]
  by_cases hv : b = y
  · rw [hv,hy]
  rw [hz _ hb hu hv]
  exact one_dvd _

theorem Model.index_one (hs : Value w s a) (ha : a ≠ 0) (hb : a ≠ branch l) :
    Nat.card (inertia k⟮s⟯ w) = 1 := by
  obtain ⟨u,_,he⟩ := m.reduction hs
  have hu := in_fiber he 0
  have hh {b : k} (ht : f l b = a) := m.parameter.ordinary ha hb ht
  refine m.branch_index hs ?_ ⟨_,hu,hh hu⟩
  intro b hv
  rw [hh hv]

theorem Model.order_finite (hs : Value w s a) :
    placeOrder w.val (algebraMap k M a - s) =
      if a = 0 then 4 else if a = branch l then 2 else 1 := by
  haveI := m.properties.2.1
  rw [finite_index m.properties.1 m.trans hs]
  split_ifs with h₀ hv
  · subst a; rw [m.index_four hs]; rfl
  · subst a; rw [m.index_two hs]; rfl
  rw [m.index_one hs h₀ hv]; rfl

end Septic.Ninety
