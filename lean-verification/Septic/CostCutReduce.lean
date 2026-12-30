import Septic.CostGrid
import Septic.CostPlace

/-! Записка 60. §4. Отсутствие решений на бесконечности после специализации и интегральность коэффициентов. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}
    {s t : Fin (m+1) → M} {e : Fin m ⊕ Fin r ≃ Fin n}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

theorem grid_place {k : Type} [Field k] [CharZero k] [Algebra k M]
    (hi : AlgebraicIndependent k x) (e : Fin m ⊕ Fin r ≃ Fin n) :
    ∃ V : ValuationSubring M, CharZero (Resid V) ∧ ∀ i, Reduces V (x i) (grid (Resid V) e i) := by
  obtain ⟨V,j,_,hj⟩ := specialize hi (grid k e)
  have hz : CharZero (Resid V) := by
    constructor
    intro a b hab
    apply Nat.cast_injective (R:=k)
    apply j.injective
    simpa only [map_natCast] using hab
  refine ⟨V,hz,fun i => ?_⟩
  obtain ⟨a|a,rfl⟩ := e.surjective i
  · simpa only [grid_left,map_add,map_natCast,map_one] using hj (e (.inl a))
  simpa only [grid_right,map_zero] using hj (e (.inr a))

theorem cut_reduce {a : M} {b : Resid V} (ht : ∀ i, Reduces V (t i) (w i))
    (ha : Reduces V a b) : Reduces V (cut t a) (cut w b) :=
  Reduces.sum univ fun i => (ha.pow _).mul (ht i)

theorem cut_moments (h : Moments m (cut t ∘ x)) (c : M) :
    Moments m (cut (fun j => c*t j) ∘ x) := by
  simpa only [Function.comp_def,cut_scale] using h.scale c

theorem reduced_moments {a : Fin n → Resid V} (h : Moments m (cut t ∘ x))
    (hx : ∀ i, Reduces V (x i) (a i)) (ht : ∀ j, Reduces V (t j) (w j)) :
    Moments m (cut w ∘ a) := by
  intro j
  have he := Reduces.sum univ fun i => (cut_reduce ht (hx i)).pow (j.val+1)
  have hz : ∑ i, cut t (x i) ^ (j.val+1) = 0 := h j
  rw [hz] at he
  exact he.unique (Reduces.zero V)

variable [CharZero (Resid V)]

theorem affine_reduce (hx : ∀ i, Reduces V (x i) (grid (Resid V) e i))
    (ht : t ≠ 0) (h : Moments m (cut t ∘ x)) :
    t 0 ≠ 0 ∧ ∃ w : Fin (m+1) → Resid V, Sol (grid (Resid V) e) w ∧
      ∀ j, Reduces V ((t 0)⁻¹ * t j) (w j) := by
  obtain ⟨c,w,hc,hw,i,hi⟩ :=
    integral_coordinates V t (show ∃ i, t i ≠ 0 by simpa [funext_iff] using ht)
  have hm := reduced_moments (cut_moments h c) hx hw
  have hn := affine (fun he => hi (congrFun he _)) hm
  have hz := right_ne_zero_of_mul ((hw 0).ne_zero hn)
  refine ⟨hz,fun j => (w 0)⁻¹ * w j,⟨inv_mul_cancel₀ hn,cut_moments hm _⟩,fun j => ?_⟩
  have he := ((hw 0).inv hn).mul (hw j)
  rwa [show (c*t 0)⁻¹ * (c*t j) = (t 0)⁻¹ * t j by field_simp] at he

theorem Sol.reduce (h : Sol x t) (hx : ∀ i, Reduces V (x i) (grid (Resid V) e i)) :
    ∃ w : Fin (m+1) → Resid V, Sol (grid (Resid V) e) w ∧ ∀ j, Reduces V (t j) (w j) := by
  have hn : t ≠ 0 := fun he => one_ne_zero (h.1.symm.trans (congrFun he 0))
  simpa only [h.1,inv_one,one_mul] using (affine_reduce hx hn h.2).2

theorem sol_exists [IsAlgClosed M] (hx : ∀ i, Reduces V (x i) (grid (Resid V) e i)) :
    ∃ t : Fin (m+1) → M, Sol x t := by
  obtain ⟨t,ht,hm⟩ := cut_exists x m
  have hn := (affine_reduce hx ht hm).1
  exact ⟨_,inv_mul_cancel₀ hn,cut_moments hm (t 0)⁻¹⟩

end Septic.Cost
