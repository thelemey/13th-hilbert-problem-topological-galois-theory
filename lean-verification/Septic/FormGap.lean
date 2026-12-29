import Septic.RegularTrace

/-! Записка 49, §7. Если ненулевая регулярная форма имеет
порядок n−1 в точке, то n есть лакуна Вейерштрасса в этой точке.
Доказательство следом, без ссылки на теорему о вычетах. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem SinglePole.trace_ne (hp : SinglePole F v n x) (hn : 0 < n)
    (hv : CurvePlace F v) (ha : v a = 1) : localTrace F⟮x⟯ a ≠ 0 := by
  let K := F⟮x⟯
  letI := finite_parameter h.fg h.trdeg (hp.transcendental hv hn)
  obtain ⟨c,hc⟩ := h.residue hv ha.le
  let u := algebraMap F M c
  have hu : u ≠ 0 := by intro hz; change v (a-u) < 1 at hc; rw [hz,sub_zero,ha] at hc; exact lt_irrefl _ hc
  have hvu : v u = 1 := val_one_of_order hu (hv.constant_order c)
  have he := (hp.trace_bound hn hv h (a-u)).trans_lt hc
  have hc' : localTrace K u = (Module.finrank K M:M)*u := by
    let t : K := ⟨u,K.algebraMap_mem c⟩
    change algebraMap K M (Algebra.trace K M (algebraMap K M t)) = _
    rw [Algebra.trace_algebraMap,nsmul_eq_mul,map_mul,map_natCast]; rfl
  have hh : localTrace K (a-u) = localTrace K a-localTrace K u := by
    simp only [localTrace,map_sub]
  have hdeg : (Module.finrank K M:M) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hvd : v (Module.finrank K M:M) = 1 :=
    val_one_of_order hdeg (by simpa only [map_natCast] using hv.constant_order (Module.finrank K M:F))
  intro hz
  rw [hh,hz,zero_sub,v.map_neg,hc',map_mul,hvu,hvd,one_mul] at he
  exact lt_irrefl _ he

theorem RegularForm.gap (hd : d ≠ 0) (hv : CurvePlace F v)
    (ha : RegularForm d a) (hn : a ≠ 0)
    (ho : placeOrder v a - placeOrder v (d (localParameter v)) = (n:ℤ)-1) :
    IsGap F v n := by
  have ht := ha.order hv hn
  have hn' : 0 < n := by omega
  refine ⟨hn',?_⟩
  rintro ⟨x,hx⟩
  have hm := hx.transcendental hv hn'
  have hd' := h.derivative_ne hd hm
  let b := a/d x
  have hb : b ≠ 0 := div_ne_zero hn hd'
  have hh : placeOrder v x ≠ 0 := by rw [hx.2.1]; omega
  have he := h.derivative_order hv hv.parameter hd hh
  have hu : placeOrder v b = 2*(n:ℤ) := by
    rw [show b = a/d x from rfl,order_div _ hn hd']
    have := hx.2.1
    omega
  have hvb : v b < 1 := (order_pos v hb).mp (by omega)
  have hl := (hx.trace_bound hn' hv h b).trans_lt hvb
  have hz : localTrace F⟮x⟯ b = 0 := by
    by_contra ht'
    apply hl.ne
    apply h.no_small hv ht'
    intro w hw
    by_cases h' : w = v
    · exact h' ▸ hl.le
    exact ha.trace_finite h hd hw hm (hx.2.2 w hw h')
  have hy : v (x^2*b) = 1 := by
    apply val_one_of_order (mul_ne_zero (pow_ne_zero _ hx.1) hb)
    rw [order_mul _ (pow_ne_zero _ hx.1) hb,order_square v hx.1,hu,hx.2.1]
    ring
  apply hx.trace_ne h hn' hv hy
  have hx2 : x^2 ∈ F⟮x⟯ := by
    rw [pow_two]
    exact F⟮x⟯.mul_mem (mem_adjoin_simple_self _ _) (mem_adjoin_simple_self _ _)
  exact (trace_times hx2 b).trans (by rw [hz,mul_zero])

end Septic
