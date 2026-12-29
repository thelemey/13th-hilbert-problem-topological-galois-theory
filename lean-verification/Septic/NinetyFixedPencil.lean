import Septic.NinetyInvariantFunction
import Septic.NinetySmaller
import Septic.NinetyProductAction

/-! Записка 52. Инвариантное накрытие прямой степени 90 над произвольным полем с точным действием. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k P] [Algebra k M]
    [IsAlgClosed k] [CharZero k] [CharZero M] {l : k} {s : M} {z : Label → M}
    [Group G] [Fintype G] {τ : G →* (P ≃ₐ[k] P)}

theorem fixed_pencil (m : Model l s z) (hτ : Function.Injective τ)
    (ρ : G →* (M ≃ₐ[k⟮s⟯] M)) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra k T) (_ : Algebra P T)
      (_ : IsScalarTower k P T) (i : M →ₐ[k] T) (r : T),
      adjoin P (Set.range i) = ⊤ ∧ Function.Injective (tensorEval P i) ∧
      Transcendental P r ∧ finrank P⟮r⟯ T = 90 ∧
      ∀ g : G, ∃ γ : T ≃ₐ[k] T, γ r = r ∧
        (∀ a, γ (algebraMap P T a) = algebraMap P T (τ g a)) ∧ ∀ b, γ (i b) = i (ρ g b) := by
  let K := AlgebraicClosure P
  obtain ⟨N,_,_,_,_,j,hj,hN⟩ := product_exists k M K
  letI : Algebra P N := ((algebraMap K N).comp (algebraMap P K)).toAlgebra
  letI : IsScalarTower P K N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k P N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply P K N,← IsScalarTower.algebraMap_apply k P K,
      ← IsScalarTower.algebraMap_apply k K N]
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  obtain ⟨T,i,hT,he⟩ := smaller_inputs P j
  have hi := smaller_injective i T.val he hj
  obtain ⟨r,hf,hr,hd⟩ := descended_function ρ m hτ i j T.val hT hN he hj
  refine ⟨T,_,_,_,_,i,r,hT,hi,hr,hd,fun g => ?_⟩
  obtain ⟨γ,ha,hb⟩ := product_action hi hT (τ g) ((ρ g).restrictScalars k)
  exact ⟨γ,hf g γ ha hb,ha,hb⟩

end Septic.Ninety
