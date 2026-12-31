import Septic.CurveIndexJetSpace
import Septic.CurveIndexJetGeneric

/-! Записка 04. §7, лемма 4. Одни конечные координаты для всех расширений поля и всех пар точек. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k E I J H G : Type} [Field k] [Field E] [Algebra k E]
variable [Fintype I] [DecidableEq I] [Fintype J] [Group G] [Fintype G]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {w : J} {x : J → E} {a : I → E}
    {m : ℕ}

def JetSpans (π : G →* Equiv.Perm J) (R : G →* Matrix I I k) (m : ℕ)
    {n : ℕ} (u : Fin n → I → MvPolynomial J k) : Prop :=
  (∀ i, JetSystem π R m (u i)) ∧ ∀ p, JetSystem π R m p → ∃ c : Fin n → k, ∑ i, c i • u i = p

theorem jet_basis (π : G →* Equiv.Perm J) (R : G →* Matrix I I k) (m : ℕ) :
    ∃ (n : ℕ) (u : Fin n → I → MvPolynomial J k), JetSpans π R m u := by
  letI := finite_jet_space π R m
  let S := jetSpace π R m
  let e := Module.finBasis k S
  refine ⟨_,fun i => (e i).val,fun i => (e i).property,fun p hp => ?_⟩
  let z : S := ⟨p,hp⟩
  refine ⟨fun i => e.repr z i,?_⟩
  have he := congrArg S.subtype (e.sum_repr z)
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

omit [DecidableEq I] [Fintype J] in
theorem jet_eval_sum {n : ℕ} (c : Fin n → k) (u : Fin n → I → MvPolynomial J k)
    (x : J → E) (a : I → E) :
    jetEval (∑ i, c i • u i) x a = ∑ i, algebraMap k E (c i) * jetEval (u i) x a := by
  simp only [jetEval,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]
  simp only [Algebra.smul_def,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end Septic.CurveIndex
