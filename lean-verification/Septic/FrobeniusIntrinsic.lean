import Septic.FrobeniusCarry
import Septic.FrobeniusCartier

/-! Записка 54. §5. Оператор на всех рациональных формах не зависит от выбора разделяющего параметра. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open KaehlerDifferential Ninety
open scoped KaehlerDifferential
variable {ω η : Ω[R⁄k]}
variable (h : CurveField k R) (hx : x ∉ pBase k R)

include h hx

theorem cartier_zero : cartier h hx 0 = 0 := (cartier_kernel h hx).mpr Exact.zero

theorem cartier_mod (he : Exact (ω-η)) : cartier h hx ω = cartier h hx η := by
  calc
    _ = cartier h hx (ω-η+η) := by rw [sub_add_cancel]
    _ = _ := by rw [cartier_add,(cartier_kernel h hx).mpr he,zero_add]

theorem cartier_log_add (a b : R) :
    cartier h hx (logTerm k (a+b)) =
      cartier h hx (logTerm k a) + cartier h hx (logTerm k b) :=
  (cartier_mod h hx (log_add k a b)).trans (cartier_add h hx _ _)

theorem cartier_log_mul {a b : R}
    (ha : cartier h hx (logTerm k a) = D k R a)
    (hb : cartier h hx (logTerm k b) = D k R b) :
    cartier h hx (logTerm k (a*b)) = D k R (a*b) := by
  rw [log_mul,cartier_add,cartier_scale,cartier_scale,hb,ha,(D k R).leibniz]

omit h hx [IsAlgClosed k] in
theorem D_power (k : Type) [Field k] [Algebra k R] (a : R) : D k R (a^17) = 0 := by
  apply test_equal
  intro d
  rw [Derivation.liftKaehlerDifferential_comp_D,derivative_power,map_zero]

theorem cartier_log (a : R) : cartier h hx (logTerm k a) = D k R a := by
  have hp (i : ℕ) : cartier h hx (logTerm k (x^i)) = D k R (x^i) := by
    induction i with
    | zero => rw [pow_zero,logTerm,(D k R).map_one_eq_zero,smul_zero,cartier_zero]
    | succ i ih =>
      rw [pow_succ]
      exact cartier_log_mul h hx ih (cartier_param h hx)
  obtain ⟨b,hb⟩ := decomposition h hx a
  rw [hb]
  have hs (I : Finset ℕ) : cartier h hx (logTerm k (∑ i ∈ I, b i^17*x^i)) =
      D k R (∑ i ∈ I, b i^17*x^i) := by
    induction I using Finset.induction_on with
    | empty => rw [sum_empty,logTerm,map_zero,smul_zero,cartier_zero]
    | @insert i I hi ih =>
      have hh : cartier h hx (logTerm k (b i ^ 17)) = D k R (b i ^ 17) := by
        rw [logTerm,D_power,smul_zero,cartier_zero]
      rw [sum_insert hi,cartier_log_add,ih,cartier_log_mul h hx hh (hp i),map_add]
  exact hs _

theorem cartier_independent (hy : y ∉ pBase k R) (ω : Ω[R⁄k]) :
    cartier h hx ω = cartier h hy ω := by
  let b := digit h hy ω
  have he : Exact (ω - b^17 • logTerm k y) := by
    rw [logTerm,smul_smul]
    exact remainder h hy ω
  rw [cartier_mod h hx he,cartier_scale,cartier_log]
  rfl

end Septic.Frobenius
