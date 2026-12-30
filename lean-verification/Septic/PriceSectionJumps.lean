import Septic.PriceSectionZeros
import Septic.FunctionGenus

/-! Записка 58. §7. Порядки ненулевых сечений в точке и размерность произвольной подсистемы. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
variable {v : Valuation D ℤᵐ⁰} {i j : ℕ}

def Occurs (V : Submodule k D) (f : Valuation D ℤᵐ⁰ → ℤ)
    (w : Point k D) (i : ℕ) : Prop :=
  ∃ x ∈ V, x ≠ 0 ∧ placeOrder w.val x + f w.val = (i:ℤ)

noncomputable def jumps (V : Submodule k D) (f : Valuation D ℤᵐ⁰ → ℤ)
    (w : Point k D) (m : ℕ) := (range (m+1)).filter (Occurs V f w)

variable [CharZero D] [IsAlgClosed k] {V : Submodule k D}

theorem mem_jumps (h : CurveField k D) (hd : Degree k f m) (hv : V ≤ divisorSpace k f) :
    i ∈ jumps V f w m ↔ Occurs V f w i := by
  refine ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨?_,hi⟩⟩
  obtain ⟨x,hx,hn,he⟩ := hi
  obtain ⟨T,ht,hm⟩ := zeros_degree h hd hn (hv hx)
  have hz : zeros f x w = i := by rw [zeros,he,Int.toNat_natCast]
  rw [mem_range]
  by_cases hh : 0 < i
  · have hh' := single_le_sum (f:=zeros f x) (fun _ _ => Nat.zero_le _) (ht w (hz.symm ▸ hh))
    omega
  omega

theorem jump_dimension (h : CurveField k D) (hd : Degree k f m) (hv : V ≤ divisorSpace k f)
    (w : Point k D) : FiniteDimensional k V ∧ finrank k V = (jumps V f w m).card := by
  let A := jumps V f w m
  have hh (i : A) := (mem_jumps h hd hv).mp i.property
  choose x hx hn he using hh
  have hi : Function.Injective fun i : A => placeOrder w.val (x i) := by
    intro i j hij
    change placeOrder w.val (x i) = placeOrder w.val (x j) at hij
    exact Subtype.ext (Int.ofNat_inj.mp ((he i).symm.trans
      ((congrArg (· + f w.val) hij).trans (he j))))
  have hu : LinearIndependent k (fun i : A => (⟨x i,hx i⟩ : V)) :=
    LinearIndependent.of_comp V.subtype (independent_orders w.property hn hi)
  obtain ⟨L,hL⟩ := h.local_functional w.property
  let H : V →ₗ[k] (A → k) :=
    LinearMap.pi fun i => (L.comp (LinearMap.mulLeft k (x i)⁻¹)).comp V.subtype
  have hi' : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    change z.val = 0
    by_contra hne
    have hc : Occurs V f w (zeros f z.val w) :=
      ⟨z.val,z.property,hne,(Int.toNat_of_nonneg ((mem_series hne).mp (hv z.property) w)).symm⟩
    let i : A := ⟨_,(mem_jumps h hd hv).mpr hc⟩
    have he' : placeOrder w.val z.val = placeOrder w.val (x i) := by
      have ht : placeOrder w.val z.val + f w.val = (i.val:ℤ) :=
        (Int.toNat_of_nonneg ((mem_series hne).mp (hv z.property) w)).symm
      exact add_right_cancel (ht.trans (he i).symm)
    have heq : w.val ((x i)⁻¹ * z.val) = 1 := by
      rw [map_mul,map_inv₀,order_equal_val hne (hn i) he',inv_mul_cancel₀ (val_ne_zero _ (hn i))]
    exact hL _ heq (congrFun hz i)
  letI : FiniteDimensional k V := FiniteDimensional.of_injective H hi'
  have hl := hu.fintype_card_le_finrank
  have hr := LinearMap.finrank_le_finrank_of_injective hi'
  rw [finrank_pi] at hr
  rw [Fintype.card_coe] at hl hr
  exact ⟨inferInstance,le_antisymm hr hl⟩

end Septic.Price
