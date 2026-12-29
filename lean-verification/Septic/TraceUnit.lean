import Septic.FormGap
import Septic.PoleBasis

/-! Записка 49, §7. След локальной единицы над единственным полюсом и двойственный базис. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

open Module
variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem SinglePole.trace_unit (hp : SinglePole F v n x) (hn : 0 < n)
    (hv : CurvePlace F v) (ha : v a = 1) : v (localTrace F⟮x⟯ a) = 1 := by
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
  have ht : v (localTrace K u) = 1 := by rw [hc',map_mul,hvu,hvd,one_mul]
  rw [hh] at he
  exact (v.map_eq_of_sub_lt (he.trans_eq ht.symm)).trans ht

theorem SinglePole.trace_same (hp : SinglePole F v n x) (hn : 0 < n)
    (hv : CurvePlace F v) (ha : a ≠ 0) (ho : (n:ℤ) ∣ placeOrder v a) :
    localTrace F⟮x⟯ a ≠ 0 ∧ placeOrder v (localTrace F⟮x⟯ a) = placeOrder v a := by
  obtain ⟨m,hm⟩ := ho
  have hx := zpow_ne_zero m hp.1
  have hu : v (x^m*a) = 1 := by
    apply val_one_of_order (mul_ne_zero hx ha)
    rw [order_mul _ hx ha,order_zpow,hp.2.1,hm]
    ring
  have hh := hp.trace_unit h hn hv hu
  rw [trace_times (F⟮x⟯.pow_mem (mem_adjoin_simple_self _ _) m)] at hh
  have ht : localTrace F⟮x⟯ a ≠ 0 := by
    intro hz
    rw [hz,mul_zero,map_zero] at hh
    exact zero_ne_one hh
  have he := order_of_unit v hh
  rw [order_mul _ hx ht,order_zpow,hp.2.1] at he
  exact ⟨ht,by rw [hm]; linear_combination he⟩

omit h [IsAlgClosed F] in
theorem trace_dual_exists (K : IntermediateField F M) [FiniteDimensional K M]
    {u : Fin n → M} (hu : LinearIndependent K u) (hn : Module.finrank K M = n) :
    ∃ z : Fin n → M, ∀ i j, localTrace K (z i * u j) = if j = i then 1 else 0 := by
  letI : Nonempty (Fin n) := ⟨⟨0,Module.finrank_pos.trans_eq hn⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hu ((Fintype.card_fin n).trans hn.symm)
  let B := Algebra.traceForm K M
  have hB := traceForm_nondegenerate K M
  refine ⟨B.dualBasis hB b,fun i j => ?_⟩
  have he := B.apply_dualBasis_left hB b i j
  have hu' : b j = u j := by simp [b,coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [hu'] at he
  unfold B at he
  rw [Algebra.traceForm_apply] at he
  rw [localTrace,he]
  split <;> simp

end Septic
