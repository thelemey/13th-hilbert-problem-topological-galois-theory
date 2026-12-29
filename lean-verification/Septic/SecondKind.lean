import Septic.GapDual

/-! Записка 49, §7. Форма с единственным полюсом любого порядка от двух. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

theorem pole_complement (hn : 0 < n) (b : Fin n → ℕ) (r : ℕ) :
    ∃ (j : Fin n) (e : ℕ), j.val + n*b j + (r+1) = n*(e+1) := by
  let l := (-(r:ℤ)-1) % n
  have hh : 0 ≤ l := Int.emod_nonneg _ (by omega)
  have he : l < n := Int.emod_lt_of_pos _ (by omega)
  let j : Fin n := ⟨l.toNat,by omega⟩
  have hj : (j.val:ℤ) = l := Int.toNat_of_nonneg hh
  have hd : n ∣ j.val + n*b j + (r+1) := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨(b j:ℤ) - ((-(r:ℤ)-1) / n),?_⟩
    push_cast
    rw [hj]
    unfold l
    linear_combination Int.emod_add_mul_ediv (-(r:ℤ)-1) n
  obtain ⟨m,hm⟩ := hd
  cases m with
  | zero => rw [mul_zero] at hm; omega
  | succ e => exact ⟨j,e,hm⟩

theorem CurveField.pole_form [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hd : d ≠ 0) (hv : CurvePlace F v) (r : ℕ) :
    ∃ a : M, a ≠ 0 ∧ (∀ w, CurvePlace F w → w ≠ v → w a ≤ w (d (localParameter w))) ∧
      placeOrder v a - placeOrder v (d (localParameter v)) = -(r:ℤ)-2 := by
  obtain ⟨n,hn,x,hp⟩ := (h.gap_bound hv).some_pole
  choose b u hu hg using fun i : Fin n => (h.gap_bound hv).least i
  have hx := hp.transcendental hv hn
  letI := finite_parameter h.fg h.trdeg hx
  obtain ⟨z,hz⟩ := trace_dual_exists F⟮x⟯ (hp.independent hv hu) (hp.degree hv hn h)
  obtain ⟨j,e,he⟩ := pole_complement hn b r
  have ht : TracePartner F⟮x⟯ u j (z j) := hz j
  let a := x^e*(z j*d x)
  have hn' := h.derivative_ne hd hx
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.1) (mul_ne_zero ht.ne_zero hn')
  refine ⟨a,ha,?_,?_⟩
  · intro w hw hw'
    have hs := finite_regular h hd hx (fun _ ha => ht.away h hp hn hv hu hg ha) hp.2.2 hw hw'
    unfold a
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le' ((show Away F v x from hp.2.2).pow e w hw hw')).trans hs
  have hh := h.derivative_order hv hv.parameter hd
    (show placeOrder v x ≠ 0 by rw [hp.2.1];omega)
  unfold a
  rw [order_mul _ (pow_ne_zero _ hp.1) (mul_ne_zero ht.ne_zero hn'),order_power,
    order_mul _ ht.ne_zero hn',ht.order h hp hv hu,hp.2.1]
  rw [hp.2.1] at hh
  have he' := congrArg (fun m : ℕ => (m:ℤ)) he
  push_cast at he' ⊢
  linear_combination hh + he'

end Septic
