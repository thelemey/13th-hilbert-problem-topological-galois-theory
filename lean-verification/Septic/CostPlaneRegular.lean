import Septic.CostPlaneTangent

/-! Записка 60. §4. Отсутствие точек на бесконечности и тривиальность касательной сохраняются при изоморфизме полей. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

def RegularPlane (A : Fin n × Fin (m+1) → M) : Prop :=
  (∀ t, t ≠ 0 → Moments m (plane A t) → t 0 ≠ 0) ∧
  ∀ t, PlaneSol A t → ∀ s, PlaneTangent A t s → s = 0

theorem regular_of_place [CharZero (Resid V)]
    (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p)) (hr : 0 < r) :
    RegularPlane A :=
  ⟨fun _ ht hm => (plane_affine_reduce hA ht hm).1,
    fun _ ht _ hs => plane_tangent hA hr ht hs⟩

variable {N : Type} [Field N] {B : Fin n × Fin (m+1) → N}

theorem plane_apply_map (f : M →+* N) (h : ∀ u, f (A u) = B u) (t : Fin (m+1) → M) (i) :
    f (plane A t i) = plane B (f ∘ t) i := by
  simp only [plane,map_sum,map_mul,h,Function.comp_apply]

theorem RegularPlane.transfer (h : RegularPlane B) (f : M →+* N)
    (hf : ∀ u, f (A u) = B u) : RegularPlane A := by
  have hm (t : Fin (m+1) → M) (ht : Moments m (plane A t)) :
      Moments m (plane B (f ∘ t)) := by
    intro j
    simpa only [map_sum,map_pow,plane_apply_map f hf,map_zero] using congrArg f (ht j)
  have hz (s : Fin (m+1) → M) (hs : f ∘ s = 0) : s = 0 := by
    funext j
    exact f.injective ((congrFun hs j).trans (map_zero f).symm)
  constructor
  · intro t hn ht he
    exact h.1 _ (fun he => hn (hz t he)) (hm t ht) (by simp [he])
  intro t ht s hs
  apply hz
  apply h.2 (f ∘ t) ⟨by simp [ht.1],hm _ ht.2⟩
  refine ⟨by simp [hs.1],fun j => ?_⟩
  simpa only [map_sum,map_mul,map_pow,plane_apply_map f hf,map_zero] using congrArg f (hs.2 j)

end Septic.Cost
