import Septic.CostRegular
import Septic.CostParameters

/-! Записка 60. §3. Достижение индекса первых сомножителей полноценным спуском с действием. -/
namespace Septic.Cost
open Finset Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {k P : Type} [Field k] [Field P] [Algebra k P]
    {τ : A →* (P ≃ₐ[k] P)} {n d : ℕ} {m : Fin n → ℕ} [∀ i, NeZero (m i)]
    {E : IntermediateField k P}

def Equivariant (τ : A →* (P ≃ₐ[k] P)) (he : base τ (AlgHom.id k P) ≤ E) (d : ℕ) : Prop :=
  let C := fixedField τ.range
  letI : Algebra C E := (toAuxiliary C (AlgHom.id k P) he).toAlgebra
  letI : IsScalarTower C E P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  ∃ D : IntermediateField k E, Algebra.trdeg k D ≤ d ∧ RegularDescent D E (orbitValues τ)

omit [Finite A] in
theorem Equivariant.forget {he : base τ (AlgHom.id k P) ≤ E} (h : Equivariant τ he d) :
    FullDescent τ (AlgHom.id k P) he d := by
  let C := fixedField τ.range
  letI : Algebra C E := (toAuxiliary C (AlgHom.id k P) he).toAlgebra
  obtain ⟨D,ht,R,hr,ha,hf,_,_,t,_⟩ := h
  exact ⟨D,ht,R,hr,ha,hf,⟨t⟩⟩

omit [Finite A] in
theorem base_id (τ : A →* (P ≃ₐ[k] P)) : base τ (AlgHom.id k P) = fixedField τ.range := by
  ext z
  exact ⟨fun ⟨_,h,he⟩ => (show _ = z from he) ▸ h,fun h => ⟨z,h,rfl⟩⟩

theorem attained [CharZero k] [IsAlgClosed k]
    (e : A ≃* Cycles m) (hu : Function.Injective τ) (d : ℕ) :
    ∃ (E : IntermediateField k P) (he : base τ (AlgHom.id k P) ≤ E),
      extensionDegree (base τ (AlgHom.id k P)) E = tailOrder m d ∧ Equivariant τ he d := by
  let B := initialGroup e d
  let E := fixedField (B.map τ)
  have he : base τ (AlgHom.id k P) ≤ E := by rw [base_id];exact field_le τ B
  refine ⟨E,he,?_,?_⟩
  · rw [base_id,subgroup_degree hu B];exact drop_index e _
  letI := Fintype.ofFinite A
  let C := fixedField τ.range
  letI : Algebra C E := (toAuxiliary C (AlgHom.id k P) he).toAlgebra
  letI : IsScalarTower C E P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ (i : Fin n) := (root_character k (m i)).some
  obtain ⟨y,hy⟩ := kummer_vectors e χ hu
  obtain ⟨D,c,w,ht,hh,hn,hc⟩ := hy.parameters d
  obtain ⟨hf,hs⟩ := action_size hu
  exact ⟨D,ht,regular_descent e χ D (orbitValues τ) hs (fun i a => hy.2 a i) hh hn c hc⟩

end Septic.Cost
