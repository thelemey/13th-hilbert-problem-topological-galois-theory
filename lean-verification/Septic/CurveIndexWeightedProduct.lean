import Septic.CurveIndexWeightedDescent

/-! Записка 04. §7. Инвариантное накрытие прямой степени 120 или 144 над полем с действием A₇. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Module IntermediateField Ninety
open scoped Classical IntermediateField WithZero TensorProduct
variable {k M P K T : Type} [Field k] [Field M] [Field P] [Field K] [Field T]
    [Algebra k M] [Algebra k P]
    [IsAlgClosed k] [CharZero k] [CharZero M]
    {j : ℕ} {s : M} {z : Label → M} {τ : A7 →* (P ≃ₐ[k] P)}

theorem PencilModel.product (m : PencilModel k j s z) (hτ : Function.Injective τ) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra k T) (_ : Algebra P T)
      (_ : IsScalarTower k P T) (r y : T) (w : Label → T),
      adjoin P (Set.range w) = ⊤ ∧ Function.Injective w ∧
      sevenPolynomial w = pencil j y ∧ Transcendental P r ∧ finrank P⟮r⟯ T = pencilDegree j ∧
      ∀ g : A7, ∃ γ : T ≃ₐ[k] T, γ r = r ∧
        (∀ a, γ (algebraMap P T a) = algebraMap P T (τ g a)) ∧ ∀ l, γ (w l) = w (g • l) := by
  let K := AlgebraicClosure P
  obtain ⟨N,_,_,_,_,j',hj,hN⟩ := product_exists k M K
  letI : Algebra P N := ((algebraMap K N).comp (algebraMap P K)).toAlgebra
  letI : IsScalarTower P K N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k P N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply P K N,← IsScalarTower.algebraMap_apply k P K,
      ← IsScalarTower.algebraMap_apply k K N]
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  obtain ⟨T,i,hT,he⟩ := smaller_inputs P j'
  have hi := smaller_injective i T.val he hj
  obtain ⟨r,hr,hd,hf⟩ := m.descended_pair hτ i j' T.val hT hN he hj
  obtain ⟨ρ,_,_,hp,_,_⟩ := m.alternating
  refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,r,i s,i ∘ z,labels_generate i m.gen hT,i.injective.comp m.inj,
    ordered_image i.toRingHom m.roots,hr,hd,fun g => ?_⟩
  obtain ⟨γ,ha,hb⟩ := product_action hi hT (τ g) (ρ g)
  have hc (l) : γ (i (z l)) = i (z (g • l)) := (hb _).trans (congrArg i (hp g l))
  exact ⟨γ,hf g γ ha hc,ha,hc⟩

end Septic.CurveIndex
