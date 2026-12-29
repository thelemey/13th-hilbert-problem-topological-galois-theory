import Septic.FrobeniusAssembly

/-! Записка 54. §6. Действие на тензорах и эквивариантность матрицы. -/
namespace Septic.Frobenius
open Finset Module
open scoped Classical
variable {k : Type} [Field k]
open scoped TensorProduct
variable {E : Type} [AddCommGroup E] [Module k E]

noncomputable def tensorMap {F : Type} [AddCommGroup F] [Module k F] (f : E →ₗ[k] F)
    (g : Equiv.Perm Label) : E ⊗[k] V k →ₗ[k] F ⊗[k] V k :=
  TensorProduct.map f (exteriorPower.map 2 (permute k g))

section
variable {F : Type} [AddCommGroup F] [Module k F] (f : E →ₗ[k] F) (g : Equiv.Perm Label)

theorem tensorMap_simple (a : E) (u v : U k) :
    tensorMap f g (a ⊗ₜ[k] biv u v) = f a ⊗ₜ[k] biv (permute k g u) (permute k g v) := by
  have he : permute k g ∘ ![u,v] = ![permute k g u,permute k g v] := by
    funext i
    fin_cases i <;> rfl
  rw [tensorMap,biv,biv,TensorProduct.map_tmul,exteriorPower.map_apply_ιMulti,he]

theorem entry_natural (t : E ⊗[k] V k) (i j : Label) :
    entry (g i) (g j) (tensorMap f g t) = f (entry i j t) := by
  refine tensor_induction (P:=fun t => entry (g i) (g j) (tensorMap f g t) =
    f (entry i j t)) t ?_ ?_ ?_
  · simp
  · intro a u v
    rw [tensorMap_simple,entry_simple,entry_simple,map_smul]
    simp only [permute_val]
  · intro a b ha hb
    simp only [map_add,ha,hb]

end

variable [CharP k 17]

theorem tensor_fixed (t : E ⊗[k] V k) (f : E →ₗ[k] E) (g : Equiv.Perm Label) :
    tensorMap f g t = t ↔ ∀ i j, f (entries t i j) = entries t (g i) (g j) := by
  constructor
  · intro h i j
    rw [entries_apply,entries_apply,← entry_natural f g,h]
  intro h
  apply entries_injective
  funext a b
  obtain ⟨i,rfl⟩ := g.surjective a
  obtain ⟨j,rfl⟩ := g.surjective b
  rw [entries_apply,entry_natural]
  exact h i j

theorem tensorMap_comp (t : E ⊗[k] V k) (f q : E →ₗ[k] E) (g r : Equiv.Perm Label) :
    tensorMap (f.comp q) (g*r) t = tensorMap f g (tensorMap q r t) := by
  apply entries_injective
  funext a b
  obtain ⟨i,rfl⟩ := (g*r).surjective a
  obtain ⟨j,rfl⟩ := (g*r).surjective b
  rw [entries_apply,entries_apply,entry_natural,LinearMap.comp_apply,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,entry_natural,entry_natural]

end Septic.Frobenius
