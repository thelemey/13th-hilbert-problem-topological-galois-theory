import Septic.CostCompare

/-! Записка 60. §3. Явная модель с действием и совместимыми геометрическими нумерациями. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ}
    {C E : Type} [Field C] [Field E] [Algebra C E] [Algebra C P]
    [Algebra E P] [IsScalarTower C E P]
variable (e : A ≃* Cycles m) (χ : ∀ i, RootCharacter k (m i)) {y w : Fin n → P}
variable (D : Type) [Field D] [Algebra D P] [Algebra D E] [IsScalarTower D E P]

def RegularDescent (E : Type) [Field E] [Algebra C E] [Algebra D E]
    [Algebra E P] [IsScalarTower C E P] [IsScalarTower D E P] (f : P →ₐ[C] (A → P)) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra D R) (_ : Module.Finite D R)
    (ρ : A →* (R ≃ₐ[D] R)) (s : P ⊗[D] R ≃ₐ[P] (A → P))
    (t : E ⊗[D] R ≃ₐ[E] E ⊗[C] P),
    (∀ a b i, s ((1:P) ⊗ₜ[D] ρ a b) i = s ((1:P) ⊗ₜ[D] b) (i*a)) ∧
    ∀ c b i, evaluate E f (t (c ⊗ₜ[D] b)) i = algebraMap E P c * s ((1:P) ⊗ₜ[D] b) i

variable [Algebra k D] [IsScalarTower k D P]

theorem regular_descent [Fintype A] [∀ i, NeZero (m i)] [FiniteDimensional C P]
    (f : P →ₐ[C] (A → P)) (hs : finrank C P = Nat.card A)
    (hy : ∀ i a, f (y i) a = factorValue e χ i a * y i)
    (hh : ∀ i, ∃ a : D, w i ^ m i = algebraMap D P a) (hw : ∀ i, w i ≠ 0)
    (c : Fin n → E) (hc : ∀ i, algebraMap E P (c i) * y i = w i) :
    RegularDescent D E f := by
  let R := smallModel e χ D w
  let s := AlgEquiv.ofBijective (evaluate P R.val) (model_split e χ D hh hw)
  obtain ⟨t,ht⟩ := compare_model e χ D f hs hy hh hw c hc
  have he (a : R) (i : A) : s ((1:P) ⊗ₜ[D] a) i = a.val i := by
    change evaluate P R.val ((1:P) ⊗ₜ[D] a) i = _
    rw [evaluate_tmul,map_one,one_mul]
    rfl
  refine ⟨R,inferInstance,inferInstance,(model_bound e χ D hh).1,
    translations e χ D w,s,t,?_,?_⟩
  · intro a b i
    rw [he,he];rfl
  intro c b i
  rw [ht,he,evaluate_tmul]
  rfl

end Septic.Cost
