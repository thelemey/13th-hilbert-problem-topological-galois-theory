import Septic.CostPlaneUpper

/-! Записка 60. §4. Любая точка общей плоскости на конусе имеет тривиальный проективный стабилизатор. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}

theorem PlaneSol.regular [CharZero M] (h : PlaneSol (specialPlane M e) t) (hr : 2 ≤ r) :
    (∀ i, plane (specialPlane M e) t i ≠ 0) ∧ invSum (plane (specialPlane M e) t) ≠ 0 := by
  constructor
  · intro i
    obtain ⟨a|a,rfl⟩ := e.surjective i
    · simpa [special_plane,pivot] using h.special.value_ne (by omega) a
    simp [special_plane,pivot,h.1]
  unfold invSum
  simp only [special_plane]
  rw [pivot_sum e (fun l => (t l)⁻¹),h.1,inv_one,mul_one]
  exact h.special.invSum_ne hr

variable {k : Type} [Field k] [CharZero k] [Algebra k M]

theorem PlaneSol.distinct (h : PlaneSol A t) (hi : AlgebraicIndependent k A)
    (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 0 < r) : Function.Injective (plane A t) := by
  intro i j hij
  by_cases hm : m = 0
  · subst m
    simp [plane,h.1] at hij
    exact congrArg Prod.fst (hi.injective hij)
  by_contra hn
  let a : Fin m := ⟨0,by omega⟩
  obtain ⟨f,ha,hb⟩ := separate e a ⟨0,hr⟩ hn
  obtain ⟨V,hV,hA⟩ := plane_place hi f
  obtain ⟨w,hw,ht⟩ := h.reduce hA
  have he := plane_reduce hA ht i
  rw [hij] at he
  have heq := he.unique (plane_reduce hA ht j)
  rw [← ha,← hb] at heq
  apply (hw.special.simple hr a).1
  simpa [special_plane,pivot,hw.1] using heq

theorem PlaneSol.free (h : PlaneSol A t) (hi : AlgebraicIndependent k A)
    (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 2 ≤ r) :
    (∀ i, plane A t i ≠ 0) ∧ invSum (plane A t) ≠ 0 ∧
      ∀ (g : Equiv.Perm (Fin n)) (c : M), (∀ i, c*plane A t i = plane A t (g i)) →
        c = 1 ∧ g = 1 := by
  obtain ⟨V,hV,hA⟩ := plane_place hi e
  obtain ⟨w,hw,ht⟩ := h.reduce hA
  obtain ⟨hn,hs⟩ := hw.regular hr
  have hu : invSum (plane A t) ≠ 0 :=
    (Reduces.sum univ fun i => (plane_reduce hA ht i).inv (hn i)).ne_zero hs
  exact ⟨fun i => (plane_reduce hA ht i).ne_zero (hn i),hu,
    fun _ _ => scalar_free (h.distinct hi e (by omega)) hu⟩

end Septic.Cost
