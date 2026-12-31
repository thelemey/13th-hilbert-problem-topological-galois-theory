import Septic.CurveIndexJetBasis

/-! Записка 04. §7, лемма 4. Умножение уравнения на инвариант с выравниванием бистепени. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k E I J H G : Type} [Field k] [Field E] [Algebra k E]
variable [Fintype I] [DecidableEq I] [Fintype J] [Group G] [Fintype G]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {w : J} {x : J → E} {a : I → E}
    {m : ℕ}
variable {p : I → MvPolynomial J k} {q : MvPolynomial J k} {d r n : ℕ}
    {u : Fin n → I → MvPolynomial J k}

omit [Fintype J] in
theorem JetSystem.multiply (hs : JetSystem π R m p) (hw : ∀ g, π g w = w)
    (hq : q.IsHomogeneous d) (hi : ∀ g, rename (π g) q = q) (hd : d ≤ r) :
    JetSystem π R (m+r) (fun j => (q * X w ^ (r-d)) * p j) := by
  constructor
  · intro g j
    simp only [map_mul,map_pow,rename_X,hw,hi,hs.1 g j,mul_sum,mul_assoc]
  intro j
  have he := (hq.mul (isHomogeneous_X_pow w (r-d))).mul (hs.2 j)
  rw [show (d + (r-d)) + jetDegree G m = jetDegree G (m+r) by unfold jetDegree;omega] at he
  exact he

omit [DecidableEq I] [Fintype J] in
theorem jet_eval_product (hx : x w = 1) (p : I → MvPolynomial J k)
    (q : MvPolynomial J k) (s : ℕ) (a : I → E) :
    jetEval (fun i => (q * X w ^ s) * p i) x a = aeval x q * jetEval p x a := by
  simp only [jetEval,map_mul,map_pow,aeval_X,hx,one_pow,one_mul,mul_sum,mul_assoc]

end Septic.CurveIndex
