import Septic.CurveIndexSliceMinimal
import Septic.NinetyTransit

/-! Записка 04. §4. Транзитивность монодромии при u = 1. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

theorem slice_labels (hz : sevenPolynomial z = slicePoly j s) (a : M) :
    (∃ i, z i = a) ↔ sliceValue j a = s := by
  rw [← slice_root,IsRoot.def,← hz]
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,
    prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero]
  exact exists_congr fun _ => eq_comm

theorem slice_at (hz : sevenPolynomial z = slicePoly j s) (i : Label) :
    sliceValue j (z i) = s := (slice_labels hz _).mp ⟨i,rfl⟩

theorem slice_permute (hz : sevenPolynomial z = slicePoly j s) (hi : Function.Injective z)
    (σ : M ≃ₐ[k⟮s⟯] M) : ∃ g ∈ Ninety.group k s z, ∀ i, σ (z i) = z (g i) := by
  have hh (i : Label) : ∃ l, z l = σ (z i) := by
    apply (slice_labels hz _).mpr
    have hu := congrArg σ (show sliceValue j (z i) = s from slice_at hz i)
    simpa only [sliceValue,map_pow,map_add,Ninety.fixes σ] using hu
  obtain ⟨g,hg⟩ := perm_of_preserves hi σ σ.injective hh
  exact ⟨g,Ninety.member.mpr ⟨σ,hg⟩,hg⟩

theorem slice_transitive [CharZero M] [IsAlgClosed k] [IsGalois k⟮s⟯ M]
    (hu : j < 7) (hc : CurveField k M) (hs : Transcendental k s)
    (hz : sevenPolynomial z = slicePoly j s) (hi : Function.Injective z) :
    IsPretransitive (Ninety.group k s z) Label := by
  constructor
  intro i l
  have hh : aeval (z l) (minpoly k⟮s⟯ (z i)) = 0 := by
    rw [← slice_minimal (slice_at hz i) hu hc hs]
    exact slice_zero (slice_at hz l)
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root'
    (IsGalois.integral k⟮s⟯ (z i)).isAlgebraic hh
  obtain ⟨g,hg,hg'⟩ := slice_permute hz hi σ
  exact ⟨⟨g,hg⟩,hi ((hg' i).symm.trans hσ)⟩

end Septic.CurveIndex
