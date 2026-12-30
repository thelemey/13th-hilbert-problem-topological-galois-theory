import Septic.PricePowerBasis

/-! Записка 58. §2. Нижняя линейная оценка для функции с заданными полюсами. -/
namespace Septic.Price
open Finset Module IntermediateField MvPolynomial
open scoped Classical WithZero IntermediateField
variable {k D : Type} [Field k] [Field D] [Algebra k D] {z : D} {v : Valuation D ℤᵐ⁰}
    {S : Finset (Valuation D ℤᵐ⁰)} {A B : Valuation D ℤᵐ⁰ → ℕ}
variable {J : Type} [Fintype J] {u : J → D}
variable [IsAlgClosed k] [CharZero D] (h : CurveField k D)

include h in
theorem curve_lower (hs : ∀ w ∈ S, CurvePlace k w) (hz : Supported k S z) :
    ∃ B : Finset D, ∀ (t : ℕ) (V : Submodule k D) (_ : FiniteDimensional k V),
      (∀ a ∈ B, ∀ j ≤ t, z^j * a ∈ V) → t * mapDegree S id z ≤ finrank k V := by
  by_cases hn : mapDegree S id z = 0
  · exact ⟨∅,fun _ _ _ _ => by simp [hn]⟩
  have ht : Transcendental k z := by
    obtain ⟨w,hw,hm⟩ : ∃ w ∈ S, placeOrder w z ≠ 0 := by
      by_contra! hh
      exact hn (sum_eq_zero (fun w hw => by simp [poleOrder,hh w hw]))
    exact (hs w hw).transcendental hm
  letI := finite_parameter h.fg h.trdeg ht
  let b := Module.finBasis k⟮z⟯ D
  refine ⟨univ.image b,fun t V _ hv => ?_⟩
  have he := power_bound h ht t (V:=V) (u:=b)
    (fun i j hj => hv _ (mem_image_of_mem _ (mem_univ i)) j hj) b.linearIndependent
  rwa [Fintype.card_fin,← h.degree hs hz ht] at he

noncomputable def plusPoles (A : Valuation D ℤᵐ⁰ → ℕ) (z : D) (t : ℕ)
    (w : Valuation D ℤᵐ⁰) : ℕ := A w + t * poleOrder w z

omit [IsAlgClosed k] [CharZero D] in
theorem space_eq (k : Type) [Field k] [Algebra k D] (A : Valuation D ℤᵐ⁰ → ℕ)
    (z : D) (t : ℕ) :
    space k (plusPoles A z t) = sections k (fun w : Point k D => w.val) point_bound
      (fun w => cap k A w * max 1 (w.val z) ^ t) := by
  have he : cap k (plusPoles A z t) =
      fun w : Point k D => cap k A w * max 1 (w.val z) ^ t := by
    funext w
    rw [cap,plusPoles,Nat.cast_add,WithZero.exp_add,cap,← exp_pole,
      ← WithZero.exp_nsmul,nsmul_eq_mul,Nat.cast_mul]
  rw [space,he]

end Septic.Price
