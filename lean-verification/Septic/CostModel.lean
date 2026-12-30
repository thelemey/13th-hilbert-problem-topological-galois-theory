import Septic.CostSeparate
import Septic.TorusModel
import Septic.CostKummer
import Septic.CostMonomials

/-! Записка 60. §3. Модель из характеров и её расщепление с заданными метками. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ}
    {E : IntermediateField k P}
variable (e : A ≃* Cycles m) (χ : ∀ i, RootCharacter k (m i)) {y w : Fin n → P}
variable (D : Type) [Field D] [Algebra D P]

noncomputable def axisValue (w : Fin n → P) (i : Fin n) (a : A) :=
  factorValue e χ i a * w i

noncomputable def smallModel (w : Fin n → P) : Subalgebra D (A → P) :=
  Algebra.adjoin D (Set.range (axisValue e χ w))

theorem axisIn (w : Fin n → P) (i : Fin n) :
    axisValue e χ w i ∈ smallModel e χ D w :=
  Algebra.subset_adjoin (Set.mem_range_self i)

theorem model_separates (hw : ∀ i, w i ≠ 0) : Distinguishes (smallModel e χ D w).val := by
  intro a b hab
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (e.injective.ne hab)
  refine ⟨⟨_,axisIn e χ D w i⟩,fun he => hi ?_⟩
  apply Multiplicative.toAdd.injective
  apply (χ i).inj
  apply (algebraMap k P).injective
  exact mul_right_cancel₀ (hw i) he

variable [∀ i, NeZero (m i)]

theorem model_bound (hh : ∀ i, ∃ a : D, w i ^ m i = algebraMap D P a) :
    FiniteDimensional D (smallModel e χ D w) ∧ finrank D (smallModel e χ D w) ≤ Nat.card A := by
  rw [Nat.card_congr e.toEquiv,cycles_card]
  apply kummer_size
  intro i
  obtain ⟨a,ha⟩ := hh i
  refine ⟨a,funext fun b => ?_⟩
  rw [Pi.pow_apply,axisValue,mul_pow,factor_pow,one_mul,ha]
  rfl

theorem model_split [Fintype A] (hh : ∀ i, ∃ a : D, w i ^ m i = algebraMap D P a)
    (hw : ∀ i, w i ≠ 0) :
    Function.Bijective (evaluate P (smallModel e χ D w).val) := by
  obtain ⟨hf,hr⟩ := model_bound e χ D hh
  let f := evaluate P (smallModel e χ D w).val
  have hs : Function.Surjective f := by
    apply finite_interpolation
    intro i j hij
    obtain ⟨a,ha⟩ := model_separates e χ D hw i j hij
    obtain ⟨b,hb⟩ := evaluate_mem (C:=P) (smallModel e χ D w).val a
    exact ⟨b,by rw [show f b = _ from hb];exact ha⟩
  have he : finrank P (P ⊗[D] (smallModel e χ D w)) = finrank P (A → P) := by
    rw [model_rank,finrank_pi,← Nat.card_eq_fintype_card]
    exact hr.antisymm (by rw [Nat.card_eq_fintype_card];exact separates_dimension _ (model_separates e χ D hw))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f.toLinearMap) he).mpr hs,hs⟩

end Septic.Cost
