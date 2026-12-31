import Septic.CurveIndexJetComplete

/-! Записка 04. §7, лемма 4. Общая матрица остаётся независимой над полем второй проекции. -/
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
open Motions Cardinal
open scoped TensorProduct

theorem jet_rows_independent {K M : Type} [Field K] [Field M] [Algebra K E] [Algebra E M]
    [Algebra K M] (hl : ∀ z, algebraMap K M z = algebraMap E M (algebraMap K E z))
    {A : Fin d × Fin n → M} {b : Fin n} {v : Fin n → E}
    (hu : Through A v) (hb : v b ≠ 0)
    (hr : #(Fin d) ≤ Algebra.trdeg K (adjoin K (Set.range (fun j => v j / v b))))
    (ho : AlgebraicIndependent E (offColumn A b)) : AlgebraicIndependent K A := by
  letI : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq hl
  exact through_independent hu hb hr ho

theorem jet_dominance [IsAlgClosed k]
    (hs : JetSpans π R (m+6) u) (hw : ∀ g, π g w = w)
    (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g) (ha : a ≠ 0)
    {s : Label → J} (h : ∀ g, ∃ e : Equiv.Perm Label, π g ∘ s = s ∘ e)
    {α β γ : E} (hz : RootLabels α β γ (x ∘ s))
    (D : IntermediateField k E) (hi : AlgebraicIndependent D ![α,β,γ]) (hd : d ≤ 2)
    {M : Type} [Field M] [Algebra E M]
    [Algebra D M] (hl : ∀ z, algebraMap D M z = algebraMap E M (algebraMap D E z))
    {A : Fin d × Fin n → M} {b : Fin n}
    (hu : Through A (fun i => jetEval (u i) x a)) (hb : jetEval (u b) x a ≠ 0)
    (ho : AlgebraicIndependent E (offColumn A b)) :
    AlgebraicIndependent D A := by
  obtain ⟨p,hp,hn⟩ := jet_generic R hw hx hf m ha
  let v (i) := jetEval (u i) x a
  let T := adjoin D (Set.range (fun j => v j / v b))
  have hm (j) : v j / v b ∈ T.restrictScalars k :=
    subset_adjoin D _ (Set.mem_range_self j)
  have he := jet_coefficients hz
    (fun _ hd => hs.elementary hw hx hp hn hb hm h hd)
  let t (j : Fin 3) : T := ⟨![α,β,γ] j,he j⟩
  have ht : AlgebraicIndependent D t := AlgebraicIndependent.of_comp T.val hi
  refine jet_rows_independent (v:=v) hl hu hb (le_trans ?_ ht.cardinalMk_le_trdeg) ho
  rw [mk_fin,mk_fin]
  exact_mod_cast (show d ≤ 3 by omega)

end Septic.CurveIndex
