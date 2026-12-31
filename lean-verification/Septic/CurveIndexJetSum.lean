import Septic.CurveIndexJetFirst
import Mathlib.Data.Matrix.Basic

/-! Записка 04. §7, лемма 4. Суммирование по группе даёт инвариантную систему той же степени. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}
open Matrix
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {p : I → MvPolynomial J k}

noncomputable def jetSum (π : G →* Equiv.Perm J) (R : G →* Matrix I I k)
    (p : I → MvPolynomial J k) (j : I) :=
  ∑ l, ∑ g, rename (π g) (p l) * C (R g⁻¹ l j)

theorem jet_sum_degree (π : G →* Equiv.Perm J) (R : G →* Matrix I I k)
    (hp : ∀ i, (p i).IsHomogeneous m) (j : I) : (jetSum π R p j).IsHomogeneous m := by
  apply IsHomogeneous.sum _ _ _ fun l _ => IsHomogeneous.sum _ _ _ fun g _ => ?_
  rw [mul_comm]
  exact (hp l).rename_isHomogeneous.C_mul _

def JetInvariant (π : G →* Equiv.Perm J) (R : G →* Matrix I I k)
    (f : I → MvPolynomial J k) : Prop :=
  ∀ s j, rename (π s) (f j) = ∑ i, f i * C (R s i j)

theorem jet_sum_invariant (π : G →* Equiv.Perm J) (R : G →* Matrix I I k)
    (p : I → MvPolynomial J k) : JetInvariant π R (jetSum π R p) := by
  intro s j
  simp only [jetSum,map_sum,map_mul,rename_C,rename_rename,sum_mul]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm,← Equiv.sum_comp (Equiv.mulLeft s)]
  apply sum_congr rfl
  intro g _
  have he : R (s*g)⁻¹ * R s = R g⁻¹ := by rw [← map_mul,_root_.mul_inv_rev,inv_mul_cancel_right]
  have hc : ∑ i, C (R (s*g)⁻¹ l i) * C (R s i j) = (C (R g⁻¹ l j) : MvPolynomial J k) := by
    simpa only [Matrix.mul_apply,map_sum,map_mul] using
      congrArg (fun A : Matrix I I k => (C (A l j) : MvPolynomial J k)) he
  simp only [Equiv.coe_mulLeft,mul_assoc]
  rw [← mul_sum,hc,map_mul]
  rfl

end Septic.CurveIndex
