import Septic.UltraField
import Septic.Constants

/-! Записка 47. Скалярные вложения и покоординатное
дифференцирование в ультрастепени поля. -/
namespace Septic
open Filter
variable {ι M : Type} [Field M] {U : Ultrafilter ι}
variable {k : Type} [Field k] [Algebra k M]

namespace Ultra

scoped instance (priority := low) base (U : Ultrafilter ι) (k M : Type) [Field k] [Field M]
    [Algebra k M] : Algebra k (Ultra U M) where
  smul := (· • ·)
  algebraMap := (germMap U M).comp ((Pi.constRingHom ι M).comp (algebraMap k M))
  commutes' _ _ := mul_comm _ _
  smul_def' a x := by
    obtain ⟨f,rfl⟩ := germ_surjective U M x
    exact (large_eq (fun i => a • f i) (fun i => algebraMap k M a * f i)).mpr
      (Eventually.of_forall fun _ => Algebra.smul_def _ _)

scoped instance (priority := low) tower : IsScalarTower k M (Ultra U M) :=
  IsScalarTower.of_algebraMap_eq (R := k) (S := M) (A := Ultra U M) fun _ => rfl

scoped instance (priority := low) char [CharZero M] : CharZero (Ultra U M) :=
  charZero_of_injective_algebraMap (algebraMap M (Ultra U M)).injective

theorem scalar (a : M) : algebraMap M (Ultra U M) a = germMap U M (fun _ => a) := rfl

def derivative (U : Ultrafilter ι) (d : Derivation k M M) :
    Derivation k (Ultra U M) (Ultra U M) where
  toFun := Germ.map d
  map_add' x y := by
    obtain ⟨f,rfl⟩ := germ_surjective U M x
    obtain ⟨g,rfl⟩ := germ_surjective U M y
    exact (large_eq (fun i => d (f i + g i)) (fun i => d (f i) + d (g i))).mpr
      (Eventually.of_forall fun _ => map_add _ _ _)
  map_smul' a x := by
    obtain ⟨f,rfl⟩ := germ_surjective U M x
    exact (large_eq (fun i => d (a • f i)) (fun i => a • d (f i))).mpr
      (Eventually.of_forall fun _ => d.map_smul _ _)
  map_one_eq_zero' := by
    exact (large_eq (fun _ => d 1) (fun _ => 0)).mpr
      (Eventually.of_forall fun _ => d.map_one_eq_zero)
  leibniz' x y := by
    obtain ⟨f,rfl⟩ := germ_surjective U M x
    obtain ⟨g,rfl⟩ := germ_surjective U M y
    exact (large_eq (fun i => d (f i * g i))
      (fun i => f i * d (g i) + g i * d (f i))).mpr
      (Eventually.of_forall fun _ => d.leibniz _ _)

theorem derivative_apply (d : Derivation k M M) (f : ι → M) :
    derivative U d (germMap U M f) = germMap U M (fun i => d (f i)) := rfl

theorem derivative_scalar (d : Derivation k M M) (a : M) :
    derivative U d (algebraMap M (Ultra U M) a) = algebraMap M (Ultra U M) (d a) := rfl

end Ultra
end Septic
