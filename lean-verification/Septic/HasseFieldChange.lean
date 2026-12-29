import Septic.HassePrimal

/-! Записка 55. §§3,5. Естественность формулы дополнительных миноров при гомоморфизмах полей. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

variable {K : Type} [Field K]

theorem patch_map (f : k →+* K) (z : Label → k) (I : Parts four)
    (v : Positions four → Label → k) :
    f.mapMatrix (Matrix.of (patchRows (rows z I) four v)) =
      Matrix.of (patchRows (rows (f ∘ z) I) four (fun a => f ∘ v a)) := by
  ext i j
  change f (patchRows (rows z I) four v i j) =
    patchRows (rows (f ∘ z) I) four (fun a => f ∘ v a) i j
  rcases head_or_tail four i with hi|⟨a,rfl⟩
  · rw [patch_head _ _ _ hi,patch_head _ _ _ hi,rows,rows,map_pow]
    rfl
  rw [patch_tail,patch_tail]
  rfl

variable [CharP k 17] [CharP K 17]

theorem map_coefficient (f : k →+* K) (z : Label → k) (I : Parts four)
    (v : Positions four → Label → k) :
    f (coefficient z I (wedge v)) = coefficient (f ∘ z) I (wedge (fun a => f ∘ v a)) := by
  simp only [coefficient,LinearMap.smul_apply,smul_eq_mul,cofactor_wedge,patched_apply]
  rw [map_mul,map_inv₀,map_delta,f.map_det,patch_map]

noncomputable def standardCoordinates (k : Type) [Field k] [CharP k 17] (four : Bool) :=
  powerCoordinates (labels_inj k) four

def baseMap {E D ι : Type} [AddCommGroup E] [AddCommGroup D] [Module k E] [Module K D]
    (e : E ≃ₗ[k] (ι → k)) (d : D ≃ₗ[K] (ι → K)) (f : k →+* K) :
    E →ₛₗ[f] D where
  toFun x := d.symm (fun i => f (e x i))
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext i
    rw [map_add,Pi.add_apply,Pi.add_apply,map_add]
  map_smul' c x := by
    rw [← map_smul]
    congr 1
    funext i
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]

noncomputable def extendScalars (f : k →+* K) (four : Bool) :
    Exterior k four →ₛₗ[f] Exterior K four :=
  baseMap (E:=Exterior k four) (D:=Exterior K four) (k:=k) (K:=K) (ι:=Parts four)
    (standardCoordinates k four) (standardCoordinates K four) f

theorem standard_extension (f : k →+* K) (x : Exterior k four) (I : Parts four) :
    coefficient (labels K) I (extendScalars f four x) = f (coefficient (labels k) I x) :=
  congrFun ((standardCoordinates K four).apply_symm_apply
    (fun J => f (coefficient (labels k) J x))) I

theorem extend_wedge (f : k →+* K) (v : Positions four → Label → k) :
    extendScalars f four (wedge v) = wedge (fun a => f ∘ v a) := by
  apply (standardCoordinates K four).injective
  funext I
  change coefficient (labels K) I _ = coefficient (labels K) I _
  rw [standard_extension,map_coefficient,show f ∘ labels k = labels K by ext;simp [labels]]


end Wedges

end Septic.HasseWitt
