import Septic.CurveIndexJetBertini
import Septic.CurveIndexJetMatrix

/-! Записка 04. §7, лемма 4. Полная система. Совместное доказательство доминирования над параметрами и геометрической целостности. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial
open scoped Classical
variable {k E I J H G : Type} [Field k] [Field E] [Algebra k E]
variable [Fintype I] [DecidableEq I] [Fintype J] [Group G] [Fintype G]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {w : J} {x : J → E} {a : I → E}
    {m : ℕ}
variable {p : I → MvPolynomial J k} {q : MvPolynomial J k} {d r n : ℕ}
    {u : Fin n → I → MvPolynomial J k}
open IntermediateField
variable {D : IntermediateField k E} {t : E}
open Motions Cardinal
open scoped TensorProduct

theorem rows_of_image [IsAlgClosed k] [CharZero E] {v : Fin n → E}
    (h : ∃ b, v b ≠ 0 ∧ 3 ≤ Algebra.trdeg k (adjoin k (Set.range (fun j => v j / v b))))
    (hd : d ≤ 2) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (_ : Algebra k M) (_ : IsScalarTower k E M)
      (A : Fin d × Fin n → M) (b : Fin n), v b ≠ 0 ∧ Through A v ∧
      AlgebraicIndependent k A ∧ AlgebraicIndependent E (offColumn A b) ∧
      adjoin E (Set.range (offColumn A b)) = ⊤ ∧ IsDomain (M ⊗[adjoin k (Set.range A)] M) ∧
      ∀ (L : Type) [Field L] [Algebra (adjoin k (Set.range A)) L]
        [Algebra.IsAlgebraic (adjoin k (Set.range A)) L],
        IsField (M ⊗[adjoin k (Set.range A)] L) := by
  obtain ⟨b,hb,hr⟩ := h
  have he : #(Fin d) + 1 ≤ Algebra.trdeg k (adjoin k (Set.range (fun j => v j / v b))) := by
    refine le_trans ?_ hr
    rw [mk_fin]
    exact_mod_cast (show d+1 ≤ 3 by omega)
  have hl : #(Fin d) ≤ Algebra.trdeg k (adjoin k (Set.range (fun j => v j / v b))) := by
    refine le_trans ?_ hr
    rw [mk_fin]
    exact_mod_cast (show d ≤ 3 by omega)
  obtain ⟨M,_,_,_,_,A,hu,hA,ho,hm⟩ := generic_rows (k:=k) (v:=v) (I:=Fin d) hb hl
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  letI : IsDomain (E ⊗[k] E) := left_tensor_domain k E E
  have hi := hu.domain_of_rank (F:=k) hb he ho hm
  have hc := hu.bertini_of_rank (F:=k) hb he ho hm
  exact ⟨M,_,_,_,inferInstance,A,b,hb,hu,hA,ho,hm,hi,fun L _ _ _ =>
    regular_tensor_field hc L⟩

theorem jet_complete [IsAlgClosed k] [CharZero E]
    (hs : JetSpans π R (m+6) u) (hw : ∀ g, π g w = w)
    (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g) (ha : a ≠ 0)
    {s : Label → J} (h : ∀ g, ∃ e : Equiv.Perm Label, π g ∘ s = s ∘ e)
    {α β γ : E} (hz : RootLabels α β γ (x ∘ s))
    (hi : AlgebraicIndependent k ![α,β,γ]) (hd : d ≤ 2) :
    let v := fun i => jetEval (u i) x a
    ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (_ : Algebra k M) (_ : IsScalarTower k E M)
      (A : Fin d × Fin n → M) (b : Fin n), v b ≠ 0 ∧ Through A v ∧
      AlgebraicIndependent k A ∧ AlgebraicIndependent E (offColumn A b) ∧
      adjoin E (Set.range (offColumn A b)) = ⊤ ∧ IsDomain (M ⊗[adjoin k (Set.range A)] M) ∧
      ∀ (L : Type) [Field L] [Algebra (adjoin k (Set.range A)) L]
        [Algebra.IsAlgebraic (adjoin k (Set.range A)) L],
        IsField (M ⊗[adjoin k (Set.range A)] L) := by
  intro v
  exact rows_of_image (k:=k) (v:=v) (jet_image hs hw hx hf ha h hz hi) hd

end Septic.CurveIndex
