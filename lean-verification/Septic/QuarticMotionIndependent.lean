import Septic.QuarticMotionFirst

/-! Записка 62. §2. Независимость B,J по модулю констант и единственность коэффициентов. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

variable [CharZero M] {a b c : M}

theorem independent (hf : Family k 7 3 (septic a b c)) (hx : RootLabels a b c x)
    (hb : B.natDegree = 4) (hD : D ≠ 0) (hd : ∀ i, D (values x B i) = 0)
    {r t d : M} (h : C r * B + C t * J a b c + C d = 0) : r = 0 ∧ t = 0 ∧ d = 0 := by
  obtain ⟨l,hl,he⟩ := lambda hf hx.inj (hamilton_roots hx) hb hD hd
  have hc := (coprime hf hl he).of_mul_right_right
  have hh := congrArg derivative h
  rw [map_add,map_add,derivative_C_mul,derivative_C_mul,derivative_C,derivative_J,
    map_zero,add_zero] at hh
  have hu : critical 7 (septic a b c) ∣ C r := by
    apply hc.dvd_of_dvd_mul_right
    exact ⟨-C t,by rw [eq_neg_of_add_eq_zero_left hh,mul_neg,mul_comm]⟩
  have hr : r = 0 := by
    by_contra hn
    have hh := natDegree_le_of_dvd hu (C_ne_zero.mpr hn)
    rw [hf.critical_degree,natDegree_C] at hh
    omega
  rw [hr,map_zero,zero_mul,zero_add] at hh
  have hn : critical 7 (septic a b c) ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [hf.critical_degree];exact hf.pos)
  have ht := C_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)
  rw [hr,ht,map_zero,zero_mul,zero_mul,zero_add,zero_add] at h
  exact ⟨hr,ht,C_eq_zero.mp h⟩

theorem unique_coordinates (hf : Family k 7 3 (septic a b c)) (hx : RootLabels a b c x)
    (hb : B.natDegree = 4) (hD : D ≠ 0) (hd : ∀ i, D (values x B i) = 0)
    {r t d r' t' d' : M} (h : C r * B + C t * J a b c + C d =
      C r' * B + C t' * J a b c + C d') : r = r' ∧ t = t' ∧ d = d' := by
  have he : C (r-r') * B + C (t-t') * J a b c + C (d-d') = 0 := by
    rw [map_sub,map_sub,map_sub]
    linear_combination h
  simpa only [sub_eq_zero] using independent hf hx hb hD hd he

end Septic.QuarticMotion
