import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.GroupTheory.OrderOfElement

/-! Записка 58. §§7–8. Нетривиальное собственное значение оператора конечного порядка. -/
namespace Septic.Price
open Equiv Module Module.End
open scoped Classical
variable {k G V : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {f : G →* Module.End k V} {s t : G} {n : ℕ} {u : k} {v : V}

omit [CharZero k] in
theorem eigen_in (T : Module.End k V) (W : Submodule k V)
    (hs : ∀ x ∈ W, T x ∈ W) (hn : ∃ x ∈ W, x ≠ 0) :
    ∃ (u : k) (v : V), v ∈ W ∧ T.HasEigenvector u v := by
  obtain ⟨x,hx,hx'⟩ := hn
  letI : Nontrivial W := ⟨⟨⟨x,hx⟩,0,fun h => hx' (congrArg Subtype.val h)⟩⟩
  obtain ⟨u,hu⟩ := Module.End.exists_eigenvalue (T.restrict (fun _ hx => hs _ hx))
  obtain ⟨v,hv⟩ := hu.exists_hasEigenvector
  exact ⟨u,v.val,v.property,mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul),
    fun hh => hv.2 (Subtype.ext hh)⟩

theorem moving_eigen (T : Module.End k V) (hn : 0 < n) (ht : T^n = 1) (hm : T ≠ 1) :
    ∃ u : k, u ≠ 1 ∧ ∃ v, T.HasEigenvector u v := by
  let W := LinearMap.range (T-1)
  have hs (x) (hx : x ∈ W) : T x ∈ W := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨T y,by simp [map_sub]⟩
  have he : ∃ x ∈ W, x ≠ 0 := by
    by_contra! hh
    apply hm
    apply LinearMap.ext
    intro x
    exact sub_eq_zero.mp (show T x - x = 0 from hh _ ⟨x,rfl⟩)
  obtain ⟨u,v,hv,he'⟩ := eigen_in T W hs he
  refine ⟨u,?_,v,he'⟩
  rintro rfl
  have hh : T v = v := he'.apply_eq_smul.trans (one_smul _ _)
  obtain ⟨x,hx⟩ := hv
  change T x - x = v at hx
  have hpow (i : ℕ) : (T^i) x = x + i • v := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_add,map_nsmul,hh,succ_nsmul,
        sub_eq_iff_eq_add.mp hx]
      abel
  have hz : (n:k) • v = 0 := by
    have hc := hpow n
    rw [ht,Module.End.one_apply] at hc
    rw [Nat.cast_smul_eq_nsmul]
    exact add_left_cancel (hc.symm.trans (add_zero _).symm)
  exact he'.2 ((smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] in
theorem eigen_power (he : (f s).HasEigenvector u v) (hs : s^n = 1) : u^n = 1 := by
  have hh := he.pow_apply n
  rw [← map_pow,hs,map_one,Module.End.one_apply] at hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (u^n - 1) • v = 0 by
    rw [sub_smul,one_smul,← hh,sub_self])).resolve_right he.2)

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] in
theorem eigen_shift (he : (f s).HasEigenvector u v) {a : G} (ha : a*t = t*s^n) :
    (f a).HasEigenvector (u^n) (f t v) := by
  refine ⟨mem_eigenspace_iff.mpr ?_,?_⟩
  · rw [← Module.End.mul_apply,← map_mul,ha,map_mul,map_pow,Module.End.mul_apply,
      he.pow_apply,map_smul]
  intro hz
  have hh := congrArg (f t⁻¹) hz
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at hh
  exact he.2 hh

end Septic.Price
