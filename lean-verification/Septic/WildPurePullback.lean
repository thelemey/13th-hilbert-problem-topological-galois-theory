import Septic.WildPure

/-! Записка 56. §3. Обычный обратный образ дифференциалов исчезает при нетривиальном чисто несепарабельном расширении. -/
namespace Septic.Wild
open Module Frobenius KaehlerDifferential
open scoped KaehlerDifferential
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [CharP L 17] [IsAlgClosed k]
    [CharP K 17] [FiniteDimensional K L] [IsPurelyInseparable K L] (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

include H in
theorem pure_pullback (hn : 1 < finrank K L) : Monodromy.push (inclusion k K L) = 0 := by
  obtain ⟨m,hm⟩ := IsPurelyInseparable.finrank_eq_pow K L 17
  cases m with
  | zero => rw [hm,pow_zero] at hn;exact (lt_irrefl _ hn).elim
  | succ m =>
    obtain ⟨e,he⟩ := pure_equiv H hm
    apply Monodromy.ext_pure
    intro a b
    obtain ⟨x,rfl⟩ := e.surjective b
    have hz : D k L (inclusion k K L (e x)) = 0 := by
      apply test_equal
      intro d
      rw [Derivation.liftKaehlerDifferential_comp_D,map_zero]
      change d (algebraMap K L (e x)) = _
      rw [he,pow_succ,pow_mul,derivative_power]
    rw [Monodromy.push_pure,hz,smul_zero,LinearMap.zero_apply]

end Septic.Wild
