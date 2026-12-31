import Septic.CurveIndexJetSpecialize
import Septic.CurveIndexJetFiber

/-! Записка 04. §7, лемма 4. Система над полем констант не имеет базисных точек даже после произвольного расширения. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k E I J H G : Type} [Field k] [Field E] [Algebra k E]
variable [Fintype I] [DecidableEq I] [Fintype J] [Group G] [Fintype G]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {w : J} {x : J → E} {a : I → E}
    {m : ℕ}

noncomputable def jetEval (p : I → MvPolynomial J k) (x : J → E) (a : I → E) :=
  ∑ i, aeval x (p i) * a i

theorem jet_generic [IsAlgClosed k] (R : G →* Matrix I I k)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    (m : ℕ) (ha : a ≠ 0) : ∃ f, JetSystem π R m f ∧ jetEval f x a ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  choose t ht using fun g : {g : G // g ≠ 1} => Function.ne_iff.mp (hf g.val g.property)
  let W (g : {g : G // g ≠ 1}) : MvPolynomial (J ⊕ I) k :=
    X (.inl (t g)) - X (.inl (π g.val (t g)))
  let z := Sum.elim x a
  have hn : aeval z (X (.inr i) * ∏ g, W g) ≠ 0 := by
    rw [map_mul,aeval_X,map_prod]
    refine mul_ne_zero hi (prod_ne_zero_iff.mpr fun g _ => ?_)
    unfold W
    rw [map_sub,aeval_X,aeval_X]
    exact sub_ne_zero.mpr (ht g)
  obtain ⟨y,hy,hu⟩ := jet_specialize hn
  let b := y ∘ Sum.inr
  let u := y ∘ Sum.inl
  have hb : b ≠ 0 := by
    intro h
    have hi' : y (.inr i) = 0 := congrFun h i
    exact hy (by rw [map_mul,eval_X,hi',zero_mul])
  have hw' : u w = 1 := by
    have hh := hu (X (.inl w) - 1) (by simp [z,hx])
    simpa [u,sub_eq_zero] using hh
  have hf' (g : G) (hg : g ≠ 1) : u ≠ u ∘ π g := by
    intro h
    let l : {g : G // g ≠ 1} := ⟨g,hg⟩
    have h₀ : eval y (W l) = 0 := by
      unfold W
      rw [map_sub,eval_X,eval_X]
      exact sub_eq_zero.mpr (congrFun h (t l))
    exact hy (by rw [map_mul,map_prod,prod_eq_zero (mem_univ l) h₀,mul_zero])
  obtain ⟨p,hp,he⟩ := jet_no_basepoint R hw hw' hf' m hb
  refine ⟨p,hp,fun hz => he ?_⟩
  let Q : MvPolynomial (J ⊕ I) k := ∑ j, rename Sum.inl (p j) * X (.inr j)
  have hh : aeval z Q = 0 := by
    simp only [Q,map_sum,map_mul,aeval_X,aeval_rename]
    exact hz
  have hh' := hu Q hh
  simp only [Q,map_sum,map_mul,eval_X,eval_rename] at hh'
  exact hh'

end Septic.CurveIndex
