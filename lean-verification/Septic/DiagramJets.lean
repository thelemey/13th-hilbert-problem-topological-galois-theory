import Septic.DiagramPencil
import Mathlib.RingTheory.Derivation.Basic

/-! Записка 47. Кольцо струй с тремя направлениями и его
функториальность при переходе к полю дробей и к вычетам. -/
namespace Septic.Diagram
open TrivSqZeroExt

abbrev Tangent (R : Type) := TrivSqZeroExt R (Fin 3 → R)

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def jetMap (φ : R →+* S) : Tangent R →+* Tangent S where
  toFun x := (φ x.fst,φ ∘ x.snd)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero φ
    · funext i; exact map_zero φ
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one φ
    · funext i; exact map_zero φ
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add φ _ _
    · funext i; exact map_add φ _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ _ _
    · funext i
      simp only [snd_mul,op_smul_eq_smul,Pi.add_apply,Pi.smul_apply]
      change φ (x.fst * y.snd i + y.fst * x.snd i) =
        φ x.fst * φ (y.snd i) + φ y.fst * φ (x.snd i)
      rw [map_add,map_mul,map_mul]

@[simp] theorem jetMap_fst (φ : R →+* S) (x : Tangent R) :
    (jetMap φ x).fst = φ x.fst := rfl

@[simp] theorem jetMap_snd (φ : R →+* S) (x : Tangent R) (i : Fin 3) :
    (jetMap φ x).snd i = φ (x.snd i) := rfl

theorem jetMap_injective {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (jetMap φ) :=
  fun _ _ he => TrivSqZeroExt.ext (h (congrArg TrivSqZeroExt.fst he))
    (funext fun i => h (congrFun (congrArg TrivSqZeroExt.snd he) i))

def scalarPart (R : Type) [CommRing R] : Tangent R →+* R :=
  (TrivSqZeroExt.fstHom R R (Fin 3 → R)).toRingHom

variable [Algebra R S]
def recordJet (d : Fin 3 → Derivation R S S) : S →+* Tangent S where
  toFun x := (x,fun i => d i x)
  map_zero' := TrivSqZeroExt.ext rfl (funext fun i => map_zero (d i))
  map_one' := TrivSqZeroExt.ext rfl (funext fun i => (d i).map_one_eq_zero)
  map_add' x y := TrivSqZeroExt.ext rfl (funext fun i => map_add (d i) x y)
  map_mul' x y := TrivSqZeroExt.ext rfl (by
    funext i
    simp only [snd_mul,op_smul_eq_smul,Pi.add_apply,Pi.smul_apply]
    change d i (x*y) = x * d i y + y * d i x
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul])

end Septic.Diagram
