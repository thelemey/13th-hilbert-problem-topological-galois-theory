import Septic.CurveIndexSquareSections
import Septic.CurveIndexFixedStars
import Septic.CurveIndexLastResidues

/-! Записка 04. §6. Два семейства тождественных квадратичных соотношений. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}
variable [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D]
open Threshold.Fano

variable (h : CurveField k D)
    (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f 84) (hc : SectionArray τ f c)
include h π hπ hf hd hc

theorem star_zero (hw : Nat.card (inertia F w) = 5)
    (hr : f w.val % 5 = 1) (i : Label) : starSum c i = 0 := by
  obtain ⟨t,ht⟩ := generator (D:=F) (w:=w) h
  rw [hw] at ht
  let a := π.symm t.val
  have ha : orderOf a = 5 := by unfold a;rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,ht]
  have hu : timesDiv 2 f w.val % (orderOf t:ℤ) = ((2:ℕ):ℤ) := by
    rw [timesDiv,ht];omega
  obtain ⟨u,hi,hx⟩ := fixed_labels ha
  by_contra hn
  have hh (j : Fin 2) (g : A7) (hg : g • i = u j) :
      t.val (τ g (starSum c i)) = τ g (starSum c i) := by
    have he (z : D) : t.val z = τ a z := by rw [← hπ,show π a = t.val from π.apply_symm_apply _]
    rw [he,hc.star_action,hg,hc.star_action,hx]
  have hl := fixed_cost h π hπ (twice_preserved hf) (hd.times 2) hn (hc.star i) t hu i
    (moveLabel _) u hi hh
  rw [hw,Nat.card_fin] at hl
  omega

theorem plane_zero (hw : Nat.card (inertia F w) = 3)
    (hr : f w.val % 3 = 1) (t : inertia F w) (ho : orderOf t = 3)
    (ha : (π.symm t.val).val.cycleType = {3,3}) (x : Planes) : planeSum c x = 0 := by
  by_contra hn
  have hu : timesDiv 2 f w.val % (orderOf t:ℤ) = ((2:ℕ):ℤ) := by
    rw [timesDiv,ho];omega
  let z := planeSum c x
  have hs : z ∈ divisorSpace k (timesDiv 2 f) := hc.plane _
  obtain ⟨T,ht,he⟩ := zeros_degree h (hd.times 2) hn hs
  have hh := zeros_sum π hπ (twice_preserved hf) w ht he
  suffices 1008 ≤ ∑ g, zeros (timesDiv 2 f) (τ g z) w by
    rw [hw] at hh
    unfold z at this
    omega
  apply plane_lower x ha
  intro g hg
  have hn' := (map_ne_zero_iff (τ g) (τ g).injective).mpr hn
  refine fixed_zeros h t hn' ((twice_preserved hf).stable g hs) ?_ hu
  rw [← π.apply_symm_apply t.val,hπ,hc.plane_action,hc.plane_action,hg]

end Septic.CurveIndex
