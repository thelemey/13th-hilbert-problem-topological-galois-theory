import Septic.CurveIndexJetVieta
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! Записка 04. §7, лемма 4. Образ полной системы имеет размерность не меньше трёх. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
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

theorem jet_image [IsAlgClosed k]
    (hs : JetSpans π R (m+6) u) (hw : ∀ g, π g w = w)
    (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g) (ha : a ≠ 0)
    {s : Label → J} (h : ∀ g, ∃ e : Equiv.Perm Label, π g ∘ s = s ∘ e)
    {α β γ : E} (hz : RootLabels α β γ (x ∘ s))
    (hi : AlgebraicIndependent k ![α,β,γ]) :
    let v := fun i => jetEval (u i) x a
    ∃ b, v b ≠ 0 ∧ 3 ≤ Algebra.trdeg k (adjoin k (Set.range (fun j => v j / v b))) := by
  intro v
  obtain ⟨p,hp,hn⟩ := jet_generic R hw hx hf m ha
  obtain ⟨q,hq,hq'⟩ := jet_generic R hw hx hf (m+6) ha
  obtain ⟨b,hb⟩ := hs.nonzero hq hq'
  let D := adjoin k (Set.range (fun j => v j / v b))
  have hu (j) : jetEval (u j) x a / jetEval (u b) x a ∈ D :=
    subset_adjoin _ _ (Set.mem_range_self j)
  have he := jet_coefficients hz (fun _ hd => hs.elementary hw hx hp hn hb hu h hd)
  let t (j : Fin 3) : D := ⟨![α,β,γ] j,he j⟩
  have ht : AlgebraicIndependent k t := AlgebraicIndependent.of_comp D.val hi
  refine ⟨b,hb,?_⟩
  simpa only [Cardinal.mk_fin,Nat.cast_ofNat] using ht.cardinalMk_le_trdeg

end Septic.CurveIndex
