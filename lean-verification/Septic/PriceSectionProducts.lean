import Septic.PriceClifford
import Septic.PriceProductPowers

/-! Записка 58. §8. Произведения полных систем сечений и оценка сверху в больших степенях. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero Pointwise
variable {k M ι : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {f : Valuation U ℤᵐ⁰ → ℤ} {r h : ℕ}

theorem series_mul {a b : U} {i : ℕ}
    (ha : a ∈ divisorSpace k (timesDiv i f)) (hb : b ∈ divisorSpace k f) :
    a*b ∈ divisorSpace k (timesDiv (i+1) f) := by
  intro w
  dsimp only
  rw [map_mul,show timesDiv (i+1) f w.val = timesDiv i f w.val + f w.val by
    simp [timesDiv,add_mul],WithZero.exp_add]
  exact mul_le_mul (ha w) (hb w) zero_le' zero_le'

theorem series_power (f : Valuation U ℤᵐ⁰ → ℤ) (i : ℕ) :
    (divisorSpace k f)^i ≤ divisorSpace k (timesDiv i f) := by
  induction i with
  | zero =>
    rw [pow_zero]
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hx
    intro w
    simp only [timesDiv,Nat.cast_zero,zero_mul,WithZero.exp_zero]
    exact w.property.2 c
  | succ i ih =>
    rw [pow_succ]
    exact Submodule.mul_le.mpr (fun _ ha _ hb => series_mul (ih ha) hb)

theorem powers_over (P : IntermediateField k M) (V : Submodule k U) (i : ℕ) :
    Submodule.span P (U.val '' (V : Set U)) ^ i ≤ Submodule.span P (U.val '' (V^i : Submodule k U)) := by
  rw [Submodule.span_pow]
  apply Submodule.span_mono
  induction i with
  | zero =>
    rw [pow_zero,Submodule.pow_zero]
    intro x hx
    rw [Set.mem_one] at hx
    exact ⟨1,Submodule.mem_one.mpr ⟨1,map_one _⟩,(map_one _).trans hx.symm⟩
  | succ i ih =>
    rw [pow_succ,Submodule.pow_succ]
    rintro _ ⟨x,hx,y,⟨b,hb,rfl⟩,rfl⟩
    obtain ⟨a,ha,rfl⟩ := ih hx
    exact ⟨a*b,Submodule.mul_mem_mul ha hb,map_mul U.val _ _⟩

theorem series_upper [CharZero M] [IsAlgClosed k]
    (hc : CurveField k U) (hd : Degree k f h) (hp : 0 < h) :
    ∃ n, finrank k (divisorSpace k (timesDiv n f)) + gapGenus k U ≤ n*h+1 := by
  let n := 2 * gapGenus k U
  have hh : 2*gapGenus k U ≤ n*h := Nat.le_mul_of_pos_right _ hp
  have := clifford hc (hd.times n)
  exact ⟨n,by omega⟩

end Septic.Price
