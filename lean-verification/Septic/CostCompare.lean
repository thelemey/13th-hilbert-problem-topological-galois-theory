import Septic.CostTranslation

/-! Записка 60. §3. Сравнение модели Куммера с алгеброй полного накрытия с сохранением всех меток. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ}
    {C E : Type} [Field C] [Field E] [Algebra C E] [Algebra C P]
    [Algebra E P] [IsScalarTower C E P]
variable (e : A ≃* Cycles m) (χ : ∀ i, RootCharacter k (m i)) {y w : Fin n → P}
variable (D : Type) [Field D] [Algebra D P] [Algebra D E] [IsScalarTower D E P]

omit [CommGroup A] in
theorem evaluation_range {R : Type} [CommRing R] [Algebra C R] (f : R →ₐ[C] (A → P))
    {T : Type} [CommRing T] [Algebra D T] (L : T →ₐ[D] (A → P)) (h : ∀ a, L a ∈ (evaluate E f).range) :
    (evaluate E L).range ≤ (evaluate E f).range := by
  rintro _ ⟨z,rfl⟩
  change evaluate E L z ∈ (evaluate E f).range
  induction z with
  | zero => rw [map_zero];exact zero_mem _
  | add x y hx hy => rw [map_add];exact add_mem hx hy
  | tmul a b =>
    change algebraMap E (A → P) a * L b ∈ (evaluate E f).range
    exact mul_mem ((evaluate E f).range.algebraMap_mem _) (h b)

theorem axes_range (f : P →ₐ[C] (A → P))
    (hy : ∀ i a, f (y i) a = factorValue e χ i a * y i)
    (c : Fin n → E) (hc : ∀ i, algebraMap E P (c i) * y i = w i) :
    (evaluate E (smallModel e χ D w).val).range ≤ (evaluate E f).range := by
  apply evaluation_range
  rintro ⟨b,hb⟩
  change b ∈ (evaluate E f).range
  unfold smallModel at hb
  let L := (evaluate E f).range
  induction hb using Algebra.adjoin_induction with
  | mem b h =>
    obtain ⟨i,rfl⟩ := h
    have hh : axisValue e χ w i = algebraMap E (A → P) (c i) * f (y i) := by
      funext a
      change factorValue e χ i a * w i = algebraMap E P (c i) * f (y i) a
      rw [hy,← hc,mul_left_comm]
    rw [hh]
    exact L.mul_mem (L.algebraMap_mem _) (evaluate_mem f _)
  | algebraMap a =>
    rw [IsScalarTower.algebraMap_apply D E (A → P)]
    exact L.algebraMap_mem _
  | add b a _ _ hb ha => exact add_mem hb ha
  | mul b a _ _ hb ha => exact mul_mem hb ha

theorem compare_model [Fintype A] [∀ i, NeZero (m i)] [FiniteDimensional C P]
    (f : P →ₐ[C] (A → P)) (hs : finrank C P = Nat.card A)
    (hy : ∀ i a, f (y i) a = factorValue e χ i a * y i)
    (hh : ∀ i, ∃ a : D, w i ^ m i = algebraMap D P a) (hw : ∀ i, w i ≠ 0)
    (c : Fin n → E) (hc : ∀ i, algebraMap E P (c i) * y i = w i) :
    ∃ t : E ⊗[D] (smallModel e χ D w) ≃ₐ[E] E ⊗[C] P,
      ∀ b, evaluate E f (t b) = evaluate E (smallModel e χ D w).val b := by
  obtain ⟨hf,hr⟩ := model_bound e χ D hh
  refine compare_algebras _ _ ?_ (axes_range e χ D f hy c hc) ?_ ?_
  · intro i j hij
    obtain ⟨a,ha⟩ := model_separates e χ D hw i j hij
    obtain ⟨b,hb⟩ := evaluate_mem (C:=E) (smallModel e χ D w).val a
    refine ⟨b,?_⟩
    rw [show evaluate E _ b = _ from hb]
    exact ha
  · rw [model_rank,← Nat.card_eq_fintype_card];exact hr
  rw [model_rank,hs,Nat.card_eq_fintype_card]

end Septic.Cost
