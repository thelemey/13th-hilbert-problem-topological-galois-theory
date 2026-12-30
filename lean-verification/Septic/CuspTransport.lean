/-! Записка 30, §§8–11. Перенос ограничения на каспы.
Множество I индексирует отмеченные точки со всеми упорядочениями. -/
namespace Septic.CuspTransport

/-- Если на каждой хорошей точке ограничение не меняется при S, это
верно на всей орбите при коммутирующем переносе. На локальных слоях
не требуется тождественность переноса и даже обратимость его записи. -/
theorem move {V I L : Type} (R : V → I → L) (S : V → V) (good : I → Prop)
    (faithful : ∀ x y, (∀ i, R x i = R y i) → x = y)
    (stable : ∀ i, good i → ∀ x, R (S x) i = R x i)
    (reach : ∀ i, ∃ j, good j ∧ ∃ (g : V → V) (t : L → L),
      (∀ y, ∃ x, g x = y) ∧ (∀ x, S (g x) = g (S x)) ∧ (∀ x, R (g x) i = t (R x j))) :
    ∀ x, S x = x := by
  intro x
  apply faithful
  intro i
  obtain ⟨j,hj,g,t,hg,hc,he⟩ := reach i
  obtain ⟨y,rfl⟩ := hg x
  rw [hc,he,he,stable j hj]

open Lean.Grind
variable {V : Type} [IntModule V]
variable (T : V → V) (rel : ∀ x, T (T x) + x = T x)
include rel

theorem cube (x : V) : T (T (T x)) = -x := by
  have h := rel x
  have k := rel (T x)
  grind

theorem sixth (x : V) : T (T (T (T (T (T x))))) = x := by
  rw [cube T rel, cube T rel]
  grind

/-- Над ℚ нет кручения порядков два и три. -/
theorem fixed (two : ∀ y : V, y+y = 0 → y = 0)
    (three : ∀ y : V, y+y+y = 0 → y = 0) (x : V)
    (h : T x = x ∨ T (T x) = x ∨ T (T (T x)) = x ∨
         T (T (T (T x))) = x ∨ T (T (T (T (T x)))) = x) : x = 0 := by
  have one (h₁ : T x = x) : x = 0 := by
    have e := rel x
    rw [h₁,h₁] at e
    grind
  have pair (h₂ : T (T x) = x) : x = 0 := by
    have e := rel x
    have e' := rel (T x)
    rw [h₂] at e
    rw [h₂] at e'
    apply three
    grind
  rcases h with h | h | h | h | h
  · exact one h
  · exact pair h
  · rw [cube T rel] at h
    apply two
    grind
  · apply pair
    exact (congrArg (fun y => T (T y)) h).symm.trans (sixth T rel x)
  · apply one
    exact (congrArg T h).symm.trans (sixth T rel x)

end Septic.CuspTransport
