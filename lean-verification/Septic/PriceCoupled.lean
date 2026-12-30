import Septic.PriceCurveTensor

/-! Записка 58. §8. Одновременное задание значений двух вложений одной рациональной функцией. -/
namespace Septic.Price
open Finset IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] {l r : F →+* Ω} {x y u v : Ω}

def Coupled (l r : F →+* Ω) (x y : Ω) : Prop := ∃ b, l b = x ∧ r b = y

namespace Coupled

theorem eq (h : Coupled l r x y) (h' : Coupled l r x v) : y = v := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  rw [l.injective hb]

theorem add (h : Coupled l r x y) (h' : Coupled l r u v) : Coupled l r (x+u) (y+v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a+b,map_add _ _ _,map_add _ _ _⟩

theorem sub (h : Coupled l r x y) (h' : Coupled l r u v) : Coupled l r (x-u) (y-v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a-b,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (h : Coupled l r x y) (h' : Coupled l r u v) : Coupled l r (x*u) (y*v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a*b,map_mul _ _ _,map_mul _ _ _⟩

theorem inv (h : Coupled l r x y) : Coupled l r x⁻¹ y⁻¹ := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a⁻¹,map_inv₀ _ _,map_inv₀ _ _⟩

theorem div (h : Coupled l r x y) (h' : Coupled l r u v) : Coupled l r (x/u) (y/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul h'.inv

theorem sum {I : Type} {x y : I → Ω} (s : Finset I)
    (h : ∀ i ∈ s, Coupled l r (x i) (y i)) :
    Coupled l r (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem generated {U M I : Type} [Field U] [Field M] [Algebra U M] {t : I → M}
    {φ ψ : M →+* Ω} (hm : adjoin U (Set.range t) = ⊤)
    (hu : ∀ a, Coupled l r (φ (algebraMap U M a)) (ψ (algebraMap U M a)))
    (ht : ∀ i, Coupled l r (φ (t i)) (ψ (t i))) (z : M) : Coupled l r (φ z) (ψ z) := by
  have hz : z ∈ adjoin U (Set.range t) := by rw [hm];trivial
  induction hz using adjoin_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz;exact ht i
  | algebraMap a => exact hu a
  | add z w _ _ h₁ h₂ => rw [map_add,map_add];exact h₁.add h₂
  | inv z _ h₁ => rw [map_inv₀,map_inv₀];exact h₁.inv
  | mul z w _ _ h₁ h₂ => rw [map_mul,map_mul];exact h₁.mul h₂

end Coupled

end Septic.Price
