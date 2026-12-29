import Septic.DualFinite

/-! Записка 49, §7. Каждой лакуне m отвечает форма порядка m−1. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {b : Fin n → ℕ} {u : Fin n → M} {z : M} {i : Fin n}

theorem SinglePole.raise {m : ℕ} (hp : SinglePole F v n x) (ha : SinglePole F v m a)
    (e : ℕ) : SinglePole F v (m+n*e) (x^e*a) := by
  refine ⟨mul_ne_zero (pow_ne_zero _ hp.1) ha.1,?_,
    ((show Away F v x from hp.2.2).pow e).mul ha.2.2⟩
  rw [order_mul _ (pow_ne_zero _ hp.1) ha.1,order_power,hp.2.1,ha.2.1]
  push_cast
  ring

theorem IsGap.complement {m : ℕ} (hm : IsGap F v m)
    (hp : SinglePole F v n x) (hn : 0 < n)
    (hu : ∀ i, SinglePole F v (i.val+n*b i) (u i)) :
    ∃ (j : Fin n) (e : ℕ), j.val+n*b j = m+n*(e+1) := by
  let j : Fin n := ⟨m%n,Nat.mod_lt _ hn⟩
  have he : j.val + n*(m/n) = m := Nat.mod_add_div _ _
  have hh : m/n < b j := by
    by_contra! h
    have hl := hp.raise (hu j) (m/n-b j)
    rw [add_assoc,← Nat.mul_add,Nat.add_sub_of_le h,he] at hl
    exact hm.2 ⟨_,hl⟩
  refine ⟨j,b j-m/n-1,?_⟩
  have hl : m/n + (b j-m/n-1+1) = b j := by omega
  calc
    _ = j.val + n*(m/n + (b j-m/n-1+1)) := by rw [hl]
    _ = _ := by rw [Nat.mul_add,← add_assoc,he]

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem CurveField.form_of_gap (hd : d ≠ 0) (hv : CurvePlace F v) {m : ℕ}
    (hm : IsGap F v m) :
    ∃ a : M, a ≠ 0 ∧ RegularForm d a ∧
      placeOrder v a - placeOrder v (d (localParameter v)) = (m:ℤ)-1 := by
  obtain ⟨n,hn,x,hp⟩ := (h.gap_bound hv).some_pole
  choose b u hu hg using fun i : Fin n => (h.gap_bound hv).least i
  have hx := hp.transcendental hv hn
  letI := finite_parameter h.fg h.trdeg hx
  obtain ⟨z,hz⟩ := trace_dual_exists F⟮x⟯ (hp.independent hv hu) (hp.degree hv hn h)
  obtain ⟨j,e,he⟩ := hm.complement hp hn hu
  have ht : TracePartner F⟮x⟯ u j (z j) := hz j
  let a := x^e*(z j*d x)
  have hn' := h.derivative_ne hd hx
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.1) (mul_ne_zero ht.ne_zero hn')
  have ho : placeOrder v a - placeOrder v (d (localParameter v)) = (m:ℤ)-1 := by
    have hh := h.derivative_order hv hv.parameter hd
      (show placeOrder v x ≠ 0 by rw [hp.2.1];omega)
    unfold a
    rw [order_mul _ (pow_ne_zero _ hp.1) (mul_ne_zero ht.ne_zero hn'),order_power,
      order_mul _ ht.ne_zero hn',ht.order h hp hv hu,he,hp.2.1]
    rw [hp.2.1] at hh
    push_cast
    linear_combination hh
  refine ⟨a,ha,?_,ho⟩
  intro w hw
  by_cases hw' : w = v
  · subst w
    have := hm.1
    exact regular_by_order h hd hv ha (by omega)
  have hs := finite_regular h hd hx (fun _ ha => ht.away h hp hn hv hu hg ha) hp.2.2 hw hw'
  unfold a
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le' ((show Away F v x from hp.2.2).pow e w hw hw')).trans hs

end Septic
