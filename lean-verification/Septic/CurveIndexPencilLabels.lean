import Septic.CurveIndexPencilMinimal

/-! Записка 04. §4. Перестановки упорядоченных меток и транзитивность монодромии. -/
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

theorem pencil_labels (hz : sevenPolynomial z = pencil j s) (a : M) :
    (∃ i, z i = a) ↔ OnPencil j s a := by
  rw [← pencil_root,IsRoot.def,← hz]
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,
    prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero]
  exact exists_congr fun _ => eq_comm

theorem pencil_at (hz : sevenPolynomial z = pencil j s) (i : Label) :
    OnPencil j s (z i) := (pencil_labels hz _).mp ⟨i,rfl⟩

theorem pencil_permute (hz : sevenPolynomial z = pencil j s) (hi : Function.Injective z)
    (σ : M ≃ₐ[k⟮s⟯] M) : ∃ g ∈ Ninety.group k s z, ∀ i, σ (z i) = z (g i) := by
  have hh (i : Label) : ∃ l, z l = σ (z i) := by
    apply (pencil_labels hz _).mpr
    have hu := congrArg σ (show (z i)^7 = s*(z i+1)^j from pencil_at hz i)
    simpa only [OnPencil,map_pow,map_mul,map_add,map_one,Ninety.fixes σ] using hu
  obtain ⟨g,hg⟩ := perm_of_preserves hi σ σ.injective hh
  exact ⟨g,Ninety.member.mpr ⟨σ,hg⟩,hg⟩

theorem pencil_transitive [CharZero M] [IsAlgClosed k] [IsGalois k⟮s⟯ M]
    (hj : 0 < j) (hu : j < 7) (hc : CurveField k M) (hs : Transcendental k s)
    (hz : sevenPolynomial z = pencil j s) (hi : Function.Injective z) :
    IsPretransitive (Ninety.group k s z) Label := by
  constructor
  intro i l
  have hh : aeval (z l) (minpoly k⟮s⟯ (z i)) = 0 := by
    rw [← (pencil_at hz i).minimal hj hu hc hs]
    exact (pencil_at hz l).zero
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root'
    (IsGalois.integral k⟮s⟯ (z i)).isAlgebraic hh
  obtain ⟨g,hg,hg'⟩ := pencil_permute hz hi σ
  exact ⟨⟨g,hg⟩,hi ((hg' i).symm.trans hσ)⟩

end Septic.CurveIndex
