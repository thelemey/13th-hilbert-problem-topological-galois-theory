import Septic.CostTwistDense

/-! Записка 60. §4. Свободность и длина всех сечений из построенного плотного семейства. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}

def StandardPlaces (r : ℕ) (A : Fin n × Fin (m+1) → M) : Prop :=
  ∀ e : Fin m ⊕ Fin r ≃ Fin n, ∃ V : ValuationSubring M, CharZero (Resid V) ∧
    ∀ p, Reduces V (A p) (specialPlane (Resid V) e p)

theorem StandardPlaces.distinct (h : StandardPlaces r A) (ht : PlaneSol A t)
    (e : Fin m ⊕ Fin r ≃ Fin n) (hm : 0 < m) (hr : 0 < r) :
    Function.Injective (plane A t) := by
  intro i j hij
  by_contra hn
  let a : Fin m := ⟨0,hm⟩
  obtain ⟨f,ha,hb⟩ := separate e a ⟨0,hr⟩ hn
  obtain ⟨V,hV,hA⟩ := h f
  obtain ⟨w,hw,hh⟩ := ht.reduce hA
  have he := plane_reduce hA hh i
  rw [hij] at he
  have heq := he.unique (plane_reduce hA hh j)
  rw [← ha,← hb] at heq
  apply (hw.special.simple hr a).1
  simpa [special_plane,pivot,hw.1] using heq

theorem StandardPlaces.free (h : StandardPlaces r A) (ht : PlaneSol A t)
    (e : Fin m ⊕ Fin r ≃ Fin n) (hm : 0 < m) (hr : 2 ≤ r) :
    Function.Injective (plane A t) ∧ (∀ i, plane A t i ≠ 0) ∧ invSum (plane A t) ≠ 0 := by
  obtain ⟨V,hV,hA⟩ := h e
  obtain ⟨w,hw,hh⟩ := ht.reduce hA
  obtain ⟨hn,hs⟩ := hw.regular hr
  exact ⟨h.distinct ht e hm (by omega),fun i => (plane_reduce hA hh i).ne_zero (hn i),
    (Reduces.sum univ fun i => (plane_reduce hA hh i).inv (hn i)).ne_zero hs⟩

open scoped Nat QuotientGroup in
theorem StandardPlaces.length [CharZero M] [IsAlgClosed M]
    {A : Fin (m+r) × Fin (m+1) → M} (h : StandardPlaces r A) (hm : 0 < m) (hr : 2 ≤ r) :
    Function.Injective (plane A) ∧
    (∀ t, t ≠ 0 → Moments m (plane A t) → t 0 ≠ 0) ∧
    (∀ t, PlaneSol A t → ∀ (g : Equiv.Perm (Fin (m+r))) (c : M),
      (∀ i, c*plane A t i = plane A t (g i)) → c = 1 ∧ g = 1) ∧
    FiniteDimensional M (RootRing M (m+1) ⧸ sectionIdeal A) ∧
    Module.finrank M (RootRing M (m+1) ⧸ sectionIdeal A) = m ! := by
  obtain ⟨V,hV,hA⟩ := h finSumFinEquiv
  refine ⟨plane_injective hA (by omega),fun _ ht hh => (plane_affine_reduce hA ht hh).1,
    fun _ ht _ _ => ?_,standard_length hA (by omega)⟩
  obtain ⟨hi,_,hs⟩ := h.free ht finSumFinEquiv hm hr
  exact scalar_free hi hs

end Septic.Cost
