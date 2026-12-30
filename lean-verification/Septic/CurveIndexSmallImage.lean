import Septic.CurveIndexCastelDegree
import Septic.CurveIndexTenSections

/-! Записка 04. §5. В малой степени поле отношений совпадает с исходным полем кривой. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
open Equiv
variable [Finite G] [IsAlgClosed k] [CharZero k] [CharZero D]
    {r : ℕ} {V : Submodule k D}

theorem small_kernel (e : G ≃* A7) (hm : m < 90) : NoSmallKernel G m := by
  letI : IsSimpleGroup A7 := simple_six_up (by rw [Fintype.card_fin];decide)
  apply no_small_simple e
  rw [A7,nat_card_alternatingGroup,Nat.card_fin]
  exact hm.trans_le (by decide)

omit [CharZero D] in
theorem low_image_top {U : IntermediateField k D} {σ : G →* (U ≃ₐ[k] U)}
    {d : ℕ} (e : G ≃* A7) (hu : CurveField k U) (hi : Function.Injective σ)
    (hb : Bundle σ d) (hp : 0 < d) (hf : 0 < finrank U D)
    (hd : d * finrank U D ≤ m) (hm : m < 90) : U = ⊤ := by
  have hh : 60 ≤ d := by
    by_contra! h
    exact no_alt_seven e hu hi hp h hb
  have ht := (Nat.mul_le_mul_right (finrank U D) hh).trans hd
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by omega)

theorem small_castel [FiniteDimensional k V]
    (e : G ≃* A7) (hc : CurveField k D) (hd : Degree k f m)
    (hv : V ≤ divisorSpace k f) (hi : Function.Injective τ)
    (hs : ∀ g, ∀ x ∈ V, τ g x ∈ V)
    (hm : m < 90) (hr : 2 ≤ r) (hw : r+1 ≤ finrank k V) :
    2 * gapGenus k D ≤ castelFormula m r := by
  obtain ⟨U,σ,d,hu,hσ,hb,hp,hl,hf,hx,hg⟩ :=
    image_comparison hc hd hv hi hs (small_kernel e hm) hr hw
  have ht := low_image_top e hu hσ hb hp hf hx hm
  let j := AlgEquiv.ofBijective U.val ⟨U.val.injective,fun y =>
    ⟨⟨y,by rw [ht];trivial⟩,rfl⟩⟩
  rw [genus_equiv j] at hg
  exact hg.trans (compare_degree hr hl)

end Septic.CurveIndex
