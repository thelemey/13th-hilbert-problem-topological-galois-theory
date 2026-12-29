import Septic.FrobeniusCoefficient
import Septic.FrobeniusExact

/-! Записка 54. §5. Оператор Картье в разделяющем параметре и его ядро на рациональных дифференциалах. -/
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

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

noncomputable def lastTerm (k : Type) [Field k] [Algebra k R] (x b : R) : Ω[R⁄k] :=
  (b^17*x^16) • D k R x

omit [CharP R 17] [IsAlgClosed k] in
theorem last_zero (k : Type) [Field k] [Algebra k R] (x : R) : lastTerm k x 0 = 0 := by
  simp [lastTerm]

omit [IsAlgClosed k] in
theorem last_add (k : Type) [Field k] [Algebra k R] (x a b : R) :
    lastTerm k x (a+b) = lastTerm k x a + lastTerm k x b := by
  have hh : (a+b)^17 = a^17+b^17 := map_add (frobenius R 17) a b
  rw [lastTerm,lastTerm,lastTerm,hh,add_mul,add_smul]

omit [IsAlgClosed k] in
theorem last_sub (k : Type) [Field k] [Algebra k R] (x a b : R) :
    lastTerm k x (a-b) = lastTerm k x a - lastTerm k x b := by
  have hh : (a-b)^17 = a^17-b^17 := map_sub (frobenius R 17) a b
  rw [lastTerm,lastTerm,lastTerm,hh,sub_mul,sub_smul]

include h hx

theorem last_exact {b : R} (he : Exact (lastTerm k x b)) : b = 0 := by
  obtain ⟨d,hd,hc⟩ := distinguished h hx
  obtain ⟨a,ha⟩ := he
  apply hc a
  have hh := congrArg d.liftKaehlerDifferential ha
  rwa [lastTerm,map_smul,Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D,hd,smul_eq_mul,mul_one] at hh

theorem unique_last {a b : R} (ha : Exact (ω-lastTerm k x a))
    (hb : Exact (ω-lastTerm k x b)) : a = b := by
  apply sub_eq_zero.mp
  apply last_exact h hx
  rw [last_sub]
  simpa only [sub_sub_sub_cancel_left] using hb.sub ha

noncomputable def digit (ω : Ω[R⁄k]) := Classical.choose (split_form h hx ω)

theorem remainder (ω : Ω[R⁄k]) : Exact (ω-lastTerm k x (digit h hx ω)) :=
  Classical.choose_spec (split_form h hx ω)

noncomputable def cartier (ω : Ω[R⁄k]) : Ω[R⁄k] := digit h hx ω • D k R x

theorem cartier_eq {a : R} (ha : Exact (ω-lastTerm k x a)) :
    cartier h hx ω = a • D k R x := by
  rw [cartier,unique_last h hx (remainder h hx ω) ha]

theorem cartier_kernel : cartier h hx ω = 0 ↔ Exact ω := by
  constructor
  · intro he
    obtain ⟨d,hd⟩ := normalized_derivation h hx
    have hh := congrArg d.liftKaehlerDifferential he
    rw [cartier,map_smul,Derivation.liftKaehlerDifferential_comp_D,hd,smul_eq_mul,
      mul_one,map_zero] at hh
    simpa only [hh,last_zero,sub_zero] using remainder h hx ω
  · intro he
    rw [cartier_eq h hx (a:=0) (by rwa [last_zero,sub_zero]),zero_smul]

theorem cartier_add (ω η : Ω[R⁄k]) : cartier h hx (ω+η) = cartier h hx ω + cartier h hx η := by
  change _ = digit h hx ω • D k R x + digit h hx η • D k R x
  rw [← add_smul]
  apply cartier_eq h hx
  rw [last_add]
  exact (show ω+η-(lastTerm k x (digit h hx ω)+lastTerm k x (digit h hx η)) =
    (ω-lastTerm k x (digit h hx ω))+(η-lastTerm k x (digit h hx η)) by abel).symm ▸
    (remainder h hx ω).add (remainder h hx η)

theorem cartier_scale (a : R) (ω : Ω[R⁄k]) :
    cartier h hx (a^17 • ω) = a • cartier h hx ω := by
  change _ = a • digit h hx ω • D k R x
  rw [smul_smul]
  apply cartier_eq h hx
  have he := (remainder h hx ω).scale a
  rwa [smul_sub,lastTerm,smul_smul,← mul_assoc,← mul_pow] at he

theorem cartier_param : cartier h hx (x^16 • D k R x) = D k R x := by
  have he : Exact (x^16 • D k R x - lastTerm k x 1) := by
    rw [lastTerm,one_pow,one_mul,sub_self]
    exact Exact.zero
  rw [cartier_eq h hx he,one_smul]

end Septic.Frobenius
