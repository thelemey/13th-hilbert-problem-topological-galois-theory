import Septic.CurveIndexJetFinite
import Septic.CurveIndexJetDual

/-! Записка 04. §7, лемма 4. На любых независимых касательных направлениях можно получить единичную матрицу. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}
open Matrix
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {p : I → MvPolynomial J k}
variable [Fintype J]
variable {a b : I → k}

noncomputable def jetEquation (p : I → MvPolynomial J k) (a : I → k) :=
  ∑ i, p i * C (a i)

theorem jet_at_pair (R : G →* Matrix I I k)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    (m : ℕ) (ha : a ≠ 0) (v : J → k) :
    ∃ f, JetSystem π R m f ∧ jetValue f x a = 0 ∧
      ∀ b, b ≠ w → eval x (pderiv b (jetEquation f a)) = v b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  obtain ⟨f,hs,he,hu⟩ := invariant_jet R hw hx hf m 0
    (fun j b => if j = i then v b / a i else 0)
  refine ⟨f,hs,by simp [jetValue,he],fun b hb => ?_⟩
  simp only [jetEquation,map_sum,pderiv_mul,pderiv_C,mul_zero,add_zero,map_mul,hu _ _ hb,eval_C]
  simp [ite_mul,div_mul_cancel₀ _ hi]

theorem jet_full_rank [DecidableEq H] (R : G →* Matrix I I k)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    (m : ℕ) (ha : a ≠ 0) {t : H → J → k} (ht : LinearIndependent k t)
    (htw : ∀ i, t i w = 0) :
    ∃ f : H → I → MvPolynomial J k, (∀ i, JetSystem π R m (f i)) ∧
      (∀ i, jetValue (f i) x a = 0) ∧
      ∀ i l, ∑ j, t l j * eval x (pderiv j (jetEquation (f i) a)) =
        if l = i then 1 else 0 := by
  choose v hv using jet_dual ht
  choose f hs he hu using fun i => jet_at_pair R hw hx hf m ha (v i)
  refine ⟨f,hs,he,fun i l => ?_⟩
  rw [← hv i l]
  apply sum_congr rfl
  intro b _
  by_cases hb : b = w
  · rw [hb,htw,zero_mul,zero_mul]
  rw [hu i b hb]

end Septic.CurveIndex
