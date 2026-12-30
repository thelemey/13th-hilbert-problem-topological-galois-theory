import Septic.CurveIndexFreeScale
import Septic.CurveIndexProjectiveScale
import Septic.PriceMoveZero
import Septic.PricePencil

/-! Записка 04. §4. Гиперплоский дивизор линеаризованных координат сохраняется группой. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable {ι : Type} {p : G →* Equiv.Perm ι} {x : ι → D}

theorem FreeCoordinates.invariant (hx : FreeCoordinates k f x)
    (ht : ∀ g i, τ g (x i) = x (p g i)) : Preserved τ f := by
  intro g w
  let v := translate (τ g) w
  have he (i) : placeOrder v.val (x i) = placeOrder w.val (x (p g i)) := by
    rw [← ht]
    rfl
  obtain ⟨i,hi⟩ := hx.2 v
  obtain ⟨l,hl⟩ := hx.2 w
  obtain ⟨r,rfl⟩ := (p g).surjective l
  have hr := hx.1 v r
  have hu := hx.1 w (p g i)
  rw [he] at hi hr
  change f v.val = f w.val
  omega

theorem FreeCoordinates.sections (hx : FreeCoordinates k f x) (hz : ∀ i, x i ≠ 0) :
    ∀ i, x i ∈ divisorSpace k f := fun i =>
  (mem_series (hz i)).mpr fun w => hx.1 w i

theorem series_positive [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hd : Degree k f m)
    (hx : ∀ i, x i ∈ divisorSpace k f) {i l : ι} (ht : Transcendental k (x i / x l)) :
    0 < m := by
  letI := finite_parameter h.fg h.trdeg ht
  exact lt_of_lt_of_le finrank_pos (Price.pencil_degree h hd (hx i) (hx l) ht)

theorem normalize_projective [CharZero D] [IsAlgClosed k] [Finite G]
    (h : CurveField k D) (hd : Degree k f m)
    (hi : Function.Injective τ) (hp : ProjectiveAction τ p x)
    (hm : ∀ i l, ∃ g, p g i = l) (hx : FreeCoordinates k f x)
    {i l : ι} (ht : Transcendental k (x i / x l)) :
    ∃ (y : ι → D) (b : Valuation D ℤᵐ⁰ → ℤ),
      Degree k b m ∧ 0 < m ∧ Preserved τ b ∧ (∀ r, y r ∈ divisorSpace k b) ∧
      (∀ r, y r ≠ 0) ∧ Transcendental k (y i / y l) ∧ ∀ g r, τ g (y r) = y (p g r) := by
  have hn : ∃ r, x r ≠ 0 :=
    ⟨i,fun he => ht (by rw [he,zero_div];exact isAlgebraic_zero)⟩
  have hz := hp.all_ne hm hn
  obtain ⟨a,ha,he⟩ := hp.scale hi hn
  have hy := hx.scale hz ha
  have hu (r) := mul_ne_zero ha (hz r)
  exact ⟨_,_,adjust_degree h hd a,series_positive h hd (hx.sections hz) ht,
    hy.invariant he,hy.sections hu,hu,by rwa [mul_div_mul_left _ _ ha],he⟩

end Septic.CurveIndex
