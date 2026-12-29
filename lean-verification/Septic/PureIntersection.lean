import Septic.FiniteConstants
import Septic.FieldDegrees
import Septic.Stage

/-! Записка 50. Рациональное расширение на одну переменную не добавляет алгебраических констант. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable {p q : M} {E : IntermediateField k M}

theorem simple_constants {F : Type} [Field F] [Algebra F M] (ht : Transcendental F p) :
    algebraicClosure F F⟮p⟯ = ⊥ := by
  have hh := pure_constants (algebraicIndependent_iff_transcendental.mpr ht)
  have he : Set.range ![p] = {p} := by ext x; simp [eq_comm]
  rw [he] at hh
  exact hh

theorem pure_intersection (hp : Transcendental E p) :
    enlarge E p ⊓ (algebraicClosure E M).restrictScalars k = E := by
  refine le_antisymm ?_ (le_inf (le_enlarge E p) (base_le _))
  rintro a ⟨ha,hb⟩
  let z : E⟮p⟯ := ⟨a,ha⟩
  have hh : z ∈ algebraicClosure E E⟮p⟯ :=
    (map_mem_algebraicClosure_iff E⟮p⟯.val).mp hb
  rw [simple_constants hp] at hh
  obtain ⟨b,he⟩ := mem_bot.mp hh
  have hv : b.val = a := congrArg E⟮p⟯.val he
  exact hv ▸ b.property

theorem enlarge_pair (E : IntermediateField k M) (p q : M) :
    enlarge (enlarge E p) q = E⟮p,q⟯.restrictScalars k := by
  rw [enlarge,enlarge,restrictScalars_adjoin_eq_sup,restrictScalars_adjoin_eq_sup,
    restrictScalars_adjoin_eq_sup]
  rw [sup_assoc,← adjoin_union]
  rw [Set.singleton_union]

end Septic.Descent
