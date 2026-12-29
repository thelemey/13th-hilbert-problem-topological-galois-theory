import Septic.FrobeniusForm
import Septic.MonodromyAction

/-! Записка 54. §5. Дифференциалы в модуле Кэлера, регулярность и точность независимо от параметра. -/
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

def Holomorphic (ω : Ω[R⁄k]) := ∀ d : Derivation k R R, RegularForm d (d.liftKaehlerDifferential ω)
def Exact (ω : Ω[R⁄k]) := ∃ a : R, D k R a = ω

omit [CharP R 17] [IsAlgClosed k] in
theorem test_equal (he : ∀ d : Derivation k R R,
    d.liftKaehlerDifferential ω = d.liftKaehlerDifferential η) : ω = η := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff R]
  intro f
  let p := f.compDer (D k R)
  have hh : p.liftKaehlerDifferential = f :=
    Derivation.liftKaehlerDifferential_unique _ _ p.liftKaehlerDifferential_comp
  rw [map_sub,sub_eq_zero,← hh]
  exact he p

theorem normalized_evaluation (h : CurveField k R) (hd : d x = 1) (ω : Ω[R⁄k]) :
    ω = d.liftKaehlerDifferential ω • D k R x := by
  have hn : x ∉ pBase k R := fun hh => one_ne_zero (hd.symm.trans (derivative_zero d hh))
  apply test_equal
  intro δ
  have he : δ.liftKaehlerDifferential = δ x • d.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext y
    change δ.liftKaehlerDifferential (D k R y) = δ x • d.liftKaehlerDifferential (D k R y)
    rw [Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul,mul_comm,
      derivative_ratio h hn d δ y,hd,mul_one]
  rw [map_smul,Derivation.liftKaehlerDifferential_comp_D,he,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_comm]

theorem test_one (h : CurveField k R) (hd : d x = 1) :
    Function.Injective d.liftKaehlerDifferential := by
  intro a b he
  exact (normalized_evaluation h hd a).trans ((congrArg (· • D k R x) he).trans
    (normalized_evaluation h hd b).symm)

noncomputable def pairForm (k : Type) [Field k] [Algebra k R] (y z : R) : Ω[R⁄k] :=
  (ordinate y z)⁻¹ • D k R (coord (y+z) (y*z))

omit [CharP R 17] [IsAlgClosed k] in
theorem evaluate (d : Derivation k R R) (y z : R) :
    d.liftKaehlerDifferential (pairForm k y z) = form d y z := by
  rw [pairForm,map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul,
    form,div_eq_mul_inv,mul_comm]

omit [CharP R 17] [IsAlgClosed k] in
theorem equivariant (σ : R ≃ₐ[k] R) (y z : R) :
    Monodromy.action σ (pairForm k y z) = pairForm k (σ y) (σ z) := by
  change Monodromy.push σ.toAlgHom _ = _
  rw [pairForm,Monodromy.push_pure,pairForm]
  simp only [ordinate,coord,topCubic,bottomCubic,denom,map_inv₀,map_add,map_mul,map_div₀,
    map_sub,map_pow,map_ofNat,AlgEquiv.coe_algHom]

end Septic.Frobenius
