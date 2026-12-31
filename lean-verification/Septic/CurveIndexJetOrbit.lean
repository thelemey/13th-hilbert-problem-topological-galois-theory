import Septic.CurveIndexJetValues

/-! Записка 04. §7, лемма 4. Инвариантные формы с произвольным джетом и дополнительными нулями. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}
open Matrix
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {p : I → MvPolynomial J k}
variable [Fintype J]

theorem jet_orbit [Fintype H] (R : G →* Matrix I I k)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    {z : H → J → k} (hz : ∀ i, z i w = 1) (he : ∀ i, x ≠ z i)
    (m : ℕ) (a : I → k) (v : I → J → k) :
    ∃ f : I → MvPolynomial J k, JetInvariant π R f ∧
      (∀ j, (f j).IsHomogeneous
        (Fintype.card ({g : G // g ≠ 1} ⊕ H)*2 + m + 1)) ∧
      (∀ j, eval x (f j) = a j) ∧ (∀ j b, b ≠ w → eval x (pderiv b (f j)) = v j b) ∧
      ∀ y : J → k, (∀ g, ∃ i, z i = y ∘ π g) → ∀ j, eval y (f j) = 0 := by
  let t : {g : G // g ≠ 1} ⊕ H → J → k := Sum.elim (fun g => x ∘ π g.val) z
  have ht (i) : t i w = 1 := by
    rcases i with g|l
    · change x (π g.val w) = 1
      rw [hw,hx]
    exact hz l
  have hu (i) : x ≠ t i := by
    rcases i with g|l
    · exact hf g.val g.property
    exact he l
  choose p hp ha hv hs using fun j => interpolate_jet hx ht hu m (a j) (v j)
  refine ⟨jetSum π R p,jet_sum_invariant _ _ _,jet_sum_degree _ _ hp,?_,?_,?_⟩
  · intro j
    exact (jet_sum_value (x:=x) (π:=π) (p:=p) R
      (fun g hg i => (hs i (.inl ⟨g,hg⟩)).1) j).trans (ha j)
  · intro j b hb
    exact (jet_sum_deriv (x:=x) (π:=π) (p:=p) R
      (fun g hg i => (hs i (.inl ⟨g,hg⟩)).2) j b).trans (hv j b hb)
  intro y hy j
  have hg (g i) : eval (y ∘ π g) (p i) = 0 := by
    obtain ⟨l,hl⟩ := hy g
    rw [← hl]
    exact (hs i (.inr l)).1
  simp only [jetSum,map_sum,map_mul,eval_rename,hg,zero_mul,sum_const_zero]

end Septic.CurveIndex
