import Septic.CurveIndexJetMultiply
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Записка 04. §7, лемма 4. В поле проективного образа лежат все инварианты ограниченной степени. -/
namespace Septic.CurveIndex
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

omit [Fintype J] in
theorem JetSpans.nonzero (hs : JetSpans π R m u) (hp : JetSystem π R m p)
    (hn : jetEval p x a ≠ 0) : ∃ i, jetEval (u i) x a ≠ 0 := by
  by_contra! h
  obtain ⟨c,rfl⟩ := hs.2 p hp
  exact hn (by rw [jet_eval_sum];simp [h])

omit [Fintype J] in
theorem JetSpans.mem (hs : JetSpans π R m u) (hp : JetSystem π R m p)
    (hu : ∀ i, jetEval (u i) x a / t ∈ D) : jetEval p x a / t ∈ D := by
  obtain ⟨c,rfl⟩ := hs.2 p hp
  rw [jet_eval_sum,div_eq_mul_inv,sum_mul]
  refine D.sum_mem fun i _ => ?_
  rw [mul_assoc,← div_eq_mul_inv]
  exact D.mul_mem (D.algebraMap_mem _) (hu i)

omit [Fintype J] in
theorem JetSpans.invariant (hs : JetSpans π R (m+r) u)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hp : JetSystem π R m p)
    (hn : jetEval p x a ≠ 0) (ht : t ≠ 0) (hu : ∀ i, jetEval (u i) x a / t ∈ D)
    (hq : q.IsHomogeneous d) (hi : ∀ g, rename (π g) q = q) (hd : d ≤ r) :
    aeval x q ∈ D := by
  have he := hs.mem (hp.multiply hw hq hi hd) hu
  have hh := hs.mem (hp.multiply hw (isHomogeneous_one J k) (fun _ => map_one _) (Nat.zero_le r)) hu
  rw [jet_eval_product hx,mul_div_assoc] at he
  rw [jet_eval_product hx,map_one,one_mul] at hh
  have hm := D.div_mem he hh
  rwa [mul_div_cancel_right₀ _ (div_ne_zero hn ht)] at hm

end Septic.CurveIndex
