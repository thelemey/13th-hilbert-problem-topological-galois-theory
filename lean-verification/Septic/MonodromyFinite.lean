import Septic.MonodromyOperator

/-! Записка 53. §1, §3. Представление на всей конечной части. Конечность образа и попадание в неё классов с конечного накрытия. -/
namespace Septic.Monodromy
open MulAction Module
open scoped Classical
variable (Δ k : Type) [Group Δ] [Field k] (V : Type) [AddCommGroup V]
   [Module k V] [DistribMulAction Δ V] [SMulCommClass Δ k V]

abbrev part := (finitePart Δ k (V:=V))

theorem part_stable (g : Δ) (x : part Δ k V) : g • x.val ∈ part Δ k V := by
  change (orbit Δ (g • x.val)).Finite
  rw [orbit_smul]
  exact x.property

def partAction : Δ →* (part Δ k V ≃ₗ[k] part Δ k V) where
  toFun g :=
    { toFun := fun x => ⟨g • x.val,part_stable Δ k V g x⟩
      invFun := fun x => ⟨g⁻¹ • x.val,part_stable Δ k V g⁻¹ x⟩
      left_inv := fun _ => Subtype.ext (inv_smul_smul _ _)
      right_inv := fun _ => Subtype.ext (smul_inv_smul _ _)
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (smul_comm g c x.val) }
  map_one' := LinearEquiv.ext (fun x => Subtype.ext (one_smul Δ x.val))
  map_mul' := fun g r => LinearEquiv.ext (fun x => Subtype.ext (mul_smul g r x.val))

theorem finite_image [FiniteDimensional k V] : Finite (partAction Δ k V).range := by
  let W := part Δ k V
  let B := finBasis k W
  let H := (partAction Δ k V).range
  let S := fun i => orbit Δ (B i).val
  letI : ∀ i, Finite (S i) := fun i => (show (S i).Finite from (B i).property).to_subtype
  have hm (r : H) (i) : (r.val (B i)).val ∈ S i := by
    obtain ⟨g,hg⟩ := r.property
    rw [← hg]
    exact ⟨g,rfl⟩
  let f : H → ∀ i, S i := fun r i => ⟨_,hm r i⟩
  apply Finite.of_injective f
  intro r t hr
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply B.ext
  intro i
  exact Subtype.ext (congrArg (fun z : S i => z.val) (congrFun hr i))

variable {Δ k V} {Γ W : Type} [Group Γ] [Finite Γ] [AddCommGroup W] [Module k W]
    (φ : Δ →* Γ) (A : W →ₗ[k] V)

theorem from_cover (h : ∀ g ∈ φ.ker, ∀ w, g • A w = A w) :
    LinearMap.range A ≤ part Δ k V := by
  rintro _ ⟨w,rfl⟩
  exact finiteOrbit_of_fixed Δ (H:=φ.ker) inferInstance (fun g hg => h g hg w)

theorem from_cover_actions (T : Γ →* (W ≃ₗ[k] W))
    (h : ∀ g w, g • A w = A (T (φ g) w)) : LinearMap.range A ≤ part Δ k V := by
  apply from_cover φ A
  intro g hg w
  rw [h,MonoidHom.mem_ker.mp hg,map_one]
  rfl

end Septic.Monodromy
