import Septic.PriceValueCompare
import Septic.CostCompare

/-! Записка 58. §4. Спуск с нумерацией геометрических точек и правыми сдвигами. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1200000
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G]
    {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G} {u w : G → M}
variable {C P : Type} [Field C] [Field P] [Algebra C P] [Algebra C E]
    [Algebra C M] [IsScalarTower C E M] {d : ℕ} {f : P →ₐ[C] (G → M)}

/-- Нумерация на меньшей модели и её совместимость с исходным торсором. -/
def RegularModel (E : IntermediateField k M) [Algebra C E] [IsScalarTower C E M]
    (f : P →ₐ[C] (G → M)) (d : ℕ) : Prop :=
  ∃ D : IntermediateField k E, Algebra.trdeg k D ≤ d ∧
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra D R) (_ : Module.Finite D R)
    (ρ : G →* (R ≃ₐ[D] R)) (s : M ⊗[D] R ≃ₐ[M] (G → M))
    (t : E ⊗[D] R ≃ₐ[E] E ⊗[C] P),
    (∀ a b i, s ((1:M) ⊗ₜ[D] ρ a b) i = s ((1:M) ⊗ₜ[D] b) (i*a)) ∧
    ∀ c b i, evaluate E f (t (c ⊗ₜ[D] b)) i = algebraMap E M c * s ((1:M) ⊗ₜ[D] b) i

theorem RegularModel.forget (h : RegularModel E f d) : HasModel C P E d := by
  obtain ⟨D,hd,R,_,_,_,_,_,t,_⟩ := h
  exact ⟨D,hd,R,inferInstance,inferInstance,inferInstance,⟨t⟩⟩

variable [CharZero M] [IsAlgClosed M] [Fintype G]

theorem value_range (hf : Distinguishes f) (ha : ∀ a, Aligned π (f a)) :
    (evaluate E (modelOver L π).val).range ≤ (evaluate E f).range := by
  letI : CharZero C := (RingHom.charZero_iff (algebraMap C M).injective).mpr inferInstance
  letI : Infinite C := Infinite.of_injective _ (Nat.cast_injective (R:=C))
  obtain ⟨w,⟨b,hb⟩,hi⟩ := primitive_map f hf
  have hw : w ∈ (evaluate E f).range := hb ▸ evaluate_mem f b
  have he : Aligned π w := hb ▸ ha b
  apply evaluation_range (L.comap E.val) f (modelOver L π).val
  intro u
  exact aligned_mem _ hw hi he (mem_modelOver.mp u.property).2

omit [CharZero M] [IsAlgClosed M] in
theorem build_regular_model {A D : Type} [Field A] [Field D] [Algebra A M]
    [Algebra C A] [IsScalarTower C A M] [Algebra D A] [Algebra D M] [IsScalarTower D A M]
    [FiniteDimensional C P]
    (R : Subalgebra D (G → M)) [FiniteDimensional D R]
    (hp : finrank C P = Nat.card G)
    (hh : finrank D R ≤ Fintype.card G) (hs : Distinguishes R.val)
    (hl : (evaluate A R.val).range ≤ (evaluate A f).range)
    (hb : Function.Bijective (evaluate M R.val))
    (φ : G →* (R ≃ₐ[D] R)) (hφ : ∀ a b i, (φ a b).val i = b.val (i*a)) :
    ∃ (s : M ⊗[D] R ≃ₐ[M] (G → M)) (t : A ⊗[D] R ≃ₐ[A] A ⊗[C] P),
      (∀ a b i, s ((1:M) ⊗ₜ[D] φ a b) i = s ((1:M) ⊗ₜ[D] b) (i*a)) ∧
      ∀ c b i, evaluate A f (t (c ⊗ₜ[D] b)) i = algebraMap A M c * s ((1:M) ⊗ₜ[D] b) i := by
  have hj : Distinguishes (evaluate A R.val) := by
    intro i j hij
    obtain ⟨a,ha⟩ := hs i j hij
    obtain ⟨b,hb⟩ := evaluate_mem (C:=A) R.val a
    exact ⟨b,by rw [show evaluate A _ b = _ from hb];exact ha⟩
  have h₁ : finrank A (A ⊗[D] R) ≤ Fintype.card G := by rw [model_rank];exact hh
  have h₂ : finrank A (A ⊗[C] P) ≤ Fintype.card G := by
    rw [model_rank,hp,Nat.card_eq_fintype_card]
  obtain ⟨t,htt⟩ := compare_algebras _ _ hj hl h₁ h₂
  let s := AlgEquiv.ofBijective (evaluate M R.val) hb
  have he (a : R) (i : G) : s ((1:M) ⊗ₜ[D] a) i = a.val i := by
    change evaluate M R.val ((1:M) ⊗ₜ[D] a) i = _
    rw [evaluate_tmul,map_one,one_mul]
    rfl
  refine ⟨s,t,?_,?_⟩
  · intro a b i
    rw [he,he,hφ]
  intro c b i
  rw [htt,he,evaluate_tmul];rfl

theorem regular_model [FiniteDimensional C P] (hf : Distinguishes f)
    (ha : ∀ a, Aligned π (f a)) (hp : finrank C P = Nat.card G)
    (hs : Distinguishes (modelOver L π).val)
    (ht : Algebra.trdeg k (L.comap E.val) ≤ d) : RegularModel E f d := by
  obtain ⟨hr,hh⟩ := model_size hs
  refine ⟨L.comap E.val,ht,modelOver L π,inferInstance,inferInstance,hr,rightAction L π,?_⟩
  exact build_regular_model (A:=E) (modelOver L π) hp hh hs (value_range hf ha)
    (value_split hs) (rightAction L π) (fun _ _ _ => rfl)

end Septic.Price
