import Septic.CostPlane

/-! Записка 60. §4. Редукция однородной системы на произвольной плоскости. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

theorem plane_scale (A : Fin n × Fin (m+1) → M) (t : Fin (m+1) → M) (c : M) (i) :
    plane A (fun j => c*t j) i = c * plane A t i := by
  simp only [plane,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem plane_sub (A : Fin n × Fin (m+1) → M) (s t : Fin (m+1) → M) (i) :
    plane A (fun j => s j - t j) i = plane A s i - plane A t i := by
  simp only [plane,mul_sub,sum_sub_distrib]

theorem plane_reduce {B : Fin n × Fin (m+1) → Resid V}
    (hA : ∀ p, Reduces V (A p) (B p)) (ht : ∀ l, Reduces V (t l) (w l)) (i) :
    Reduces V (plane A t i) (plane B w i) :=
  Reduces.sum univ fun l => (hA (i,l)).mul (ht l)

theorem plane_moments (h : Moments m (plane A t)) (c : M) :
    Moments m (plane A (fun j => c*t j)) := by
  intro j
  simp only [plane_scale]
  exact h.scale c j

theorem plane_reduced_moments {B : Fin n × Fin (m+1) → Resid V}
    (h : Moments m (plane A t)) (hA : ∀ p, Reduces V (A p) (B p))
    (ht : ∀ l, Reduces V (t l) (w l)) : Moments m (plane B w) := by
  intro j
  have he := Reduces.sum univ fun i => (plane_reduce hA ht i).pow (j.val+1)
  rw [h j] at he
  exact he.unique (Reduces.zero V)

variable [CharZero (Resid V)]

theorem plane_affine_reduce (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p))
    (ht : t ≠ 0) (h : Moments m (plane A t)) :
    t 0 ≠ 0 ∧ ∃ w : Fin (m+1) → Resid V, PlaneSol (specialPlane (Resid V) e) w ∧
      ∀ j, Reduces V ((t 0)⁻¹ * t j) (w j) := by
  obtain ⟨c,w,hc,hw,i,hi⟩ :=
    integral_coordinates V t (show ∃ i, t i ≠ 0 by simpa [funext_iff] using ht)
  have hm := plane_reduced_moments (plane_moments h c) hA hw
  have hn := plane_affine (fun he => hi (congrFun he _)) hm
  have hz := right_ne_zero_of_mul ((hw 0).ne_zero hn)
  refine ⟨hz,fun j => (w 0)⁻¹ * w j,⟨inv_mul_cancel₀ hn,plane_moments hm _⟩,fun j => ?_⟩
  have he := ((hw 0).inv hn).mul (hw j)
  rwa [show (c*t 0)⁻¹ * (c*t j) = (t 0)⁻¹ * t j by field_simp] at he

theorem PlaneSol.reduce (h : PlaneSol A t)
    (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p)) :
    ∃ w : Fin (m+1) → Resid V, PlaneSol (specialPlane (Resid V) e) w ∧
      ∀ j, Reduces V (t j) (w j) := by
  have hn : t ≠ 0 := fun he => one_ne_zero (h.1.symm.trans (congrFun he 0))
  simpa only [h.1,inv_one,one_mul] using (plane_affine_reduce hA hn h.2).2

end Septic.Cost
