import Septic.PriceSectionZeros

/-! Записка 04. §§3, 4. Главный дивизор при изменении рационального представителя гиперплоского класса. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Pic MulAction
open scoped Classical WithZero IntermediateField
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable {ι : Type} {p : G →* Equiv.Perm ι} {x : ι → D}

noncomputable def adjust (k : Type) [Field k] [Algebra k D]
    (f : Valuation D ℤᵐ⁰ → ℤ) (a : D) (v : Valuation D ℤᵐ⁰) : ℤ :=
  if CurvePlace k v then f v - placeOrder v a else 0

theorem adjust_at (w : Point k D) :
    adjust k f a w.val = f w.val - placeOrder w.val a := if_pos w.property

theorem adjust_degree [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hd : Degree k f m) (a : D) : Degree k (adjust k f a) m := by
  obtain ⟨S,hs,he⟩ := hd
  obtain ⟨R,hr,ht⟩ := h.support {a}
  let U := S ∪ R
  have hu (w) (hw : w ∈ U) : CurvePlace k w :=
    (mem_union.mp hw).elim (hs.valid w) (hr w)
  have hc : Support k f U := ⟨hu,fun w hw => mem_union_left _ (hs.cover _ hw)⟩
  have ha : Supported k U a :=
    fun w hw hn => mem_union_right _ (ht a (mem_singleton_self _) w hw hn)
  refine ⟨U,⟨hu,?_⟩,?_⟩
  · intro w hw
    by_contra hn
    have hz := not_ne_iff.mp (mt (hc.cover w) hn)
    apply hw
    unfold adjust
    split
    · next hv => rw [hz,not_ne_iff.mp (mt (ha w hv) hn),sub_zero]
    rfl
  have hv (w) (hw : w ∈ U) : adjust k f a w = f w - placeOrder w a := if_pos (hu w hw)
  rw [sum_congr rfl hv,sum_sub_distrib,h.sum hu ha,hc.sum hs,he,sub_zero]

def FreeCoordinates (k : Type) [Field k] [Algebra k D]
    (f : Valuation D ℤᵐ⁰ → ℤ) (x : ι → D) :=
  (∀ w : Point k D, ∀ i, 0 ≤ placeOrder w.val (x i) + f w.val) ∧
  ∀ w : Point k D, ∃ i, placeOrder w.val (x i) + f w.val = 0

theorem FreeCoordinates.scale (hx : FreeCoordinates k f x)
    (hz : ∀ i, x i ≠ 0) (ha : a ≠ 0) :
    FreeCoordinates k (adjust k f a) (fun i => a*x i) := by
  constructor
  · intro w i
    rw [adjust_at w,order_mul _ ha (hz i)]
    have := hx.1 w i
    omega
  intro w
  obtain ⟨i,hi⟩ := hx.2 w
  exact ⟨i,by rw [adjust_at w,order_mul _ ha (hz i)];omega⟩

end Septic.CurveIndex
