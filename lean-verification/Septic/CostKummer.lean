import Septic.CostFixedDegree

/-! Записка 60. §3. Явные собственные векторы для всех инвариантных множителей. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ} [∀ i, NeZero (m i)]
    {E : IntermediateField k P}

theorem free_element [CharZero k] (hu : Function.Injective τ) :
    ∃ z, IsAlgebraic (fixedField τ.range) z ∧ ∀ g ∈ pointStab τ z, g = 1 := by
  let C := fixedField τ.range
  obtain ⟨h,_⟩ := action_size hu
  obtain ⟨z,hz⟩ := Field.exists_primitive_element C P
  refine ⟨z,Algebra.IsAlgebraic.isAlgebraic (R:=C) z,fun g hg => ?_⟩
  apply hu
  rw [map_one]
  apply AlgEquiv.ext
  intro b
  change τ g b = b
  have hb : b ∈ C⟮z⟯ := by rw [hz];trivial
  induction hb using adjoin_induction with
  | mem a ha => rw [Set.mem_singleton_iff.mp ha];exact hg
  | algebraMap a => exact (mem_fixedField_iff _ _).mp a.property _ ⟨g,rfl⟩
  | add a b _ _ ha hb => rw [map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,ha,hb]
  | inv a _ ha => rw [map_inv₀,ha]

variable (e : A ≃* Cycles m) (χ : ∀ i, RootCharacter k (m i))

noncomputable def factorValue (i : Fin n) (a : A) : P :=
  algebraMap k P ((χ i).val (e a i).toAdd)

omit [Finite A] [∀ i, NeZero (m i)] in
theorem factor_pow (i : Fin n) (a : A) : (factorValue (P:=P) e χ i a) ^ m i = 1 := by
  rw [factorValue,← map_pow,(χ i).pow_eq_one,map_one]

omit [Finite A] [∀ i, NeZero (m i)] in
theorem factor_mul (i : Fin n) (a b : A) :
    factorValue (P:=P) e χ i (a*b) = factorValue e χ i a * factorValue e χ i b := by
  unfold factorValue
  rw [map_mul,Pi.mul_apply,← map_mul,← (χ i).add]
  rfl

def Eigen (τ : A →* (P ≃ₐ[k] P)) (y : Fin n → P) : Prop :=
  (∀ i, y i ≠ 0) ∧ ∀ a i, τ a (y i) = factorValue e χ i a * y i

omit [∀ i, NeZero (m i)] in
theorem kummer_vectors [CharZero k] (hu : Function.Injective τ) :
    ∃ y, Eigen e χ τ y := by
  obtain ⟨z,hz,hs⟩ := free_element hu
  have hf : Torus.Fixes τ (fixedField τ.range) :=
    fun g a ha => (mem_fixedField_iff _ _).mp ha _ ⟨g,rfl⟩
  have hh (i : Fin n) : ∃ a : P, a ≠ 0 ∧ ∀ g, τ g a = factorValue e χ i g * a := by
    obtain ⟨a,hn,_,ha⟩ := cyclic_vector (χ i) hf hz (fun g => (e g i).toAdd)
      (fun g h => by dsimp only;rw [map_mul];rfl)
      (fun g hg => by dsimp only;rw [hs g hg,map_one];rfl)
    exact ⟨a,hn,ha⟩
  choose y hn hy using hh
  exact ⟨y,hn,fun g i => hy i g⟩

end Septic.Cost
