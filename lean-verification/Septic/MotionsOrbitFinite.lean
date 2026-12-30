import Septic.MotionsOrbitSystem
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Записка 61. §6. Выбор конечного семейства форм над константами, достаточного одновременно над всеми расширениями. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]

def OrbitCoordinates (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (S : Finset (MvPolynomial (Fin n) k)) : Prop :=
  (↑S : Set _) ⊆ Set.range (orbitSection (k:=k) G i) ∧ orbitSystem k G i = Submodule.span k (↑S : Set _)

theorem orbit_coordinates (k : Type) [Field k] (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    ∃ S : Finset (MvPolynomial (Fin n) k), OrbitCoordinates G i S := by
  have he : orbitSystem k G i ≤ restrictTotalDegree (Fin n) k (Fintype.card G) := by
    intro P hP
    have hh : IsHomogeneous P (Fintype.card G) := system_homogeneous k G i hP
    exact (mem_restrictTotalDegree _ _ _).mpr hh.totalDegree_le
  have hf : Module.Finite k (orbitSystem k G i) :=
    Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)
  exact (Submodule.fg_span_iff_fg_span_finset_subset _).mp (Module.Finite.iff_fg.mp hf)

variable {S : Finset (MvPolynomial (Fin n) k)}

theorem OrbitCoordinates.homogeneous (h : OrbitCoordinates G i S) {P} (hp : P ∈ S) :
    IsHomogeneous P (Fintype.card G) := by
  obtain ⟨v,rfl⟩ := h.1 hp
  exact orbit_homogeneous G i v

theorem OrbitCoordinates.extend (h : OrbitCoordinates G i S) {c : M}
    (he : ∀ P ∈ S, aeval y P = c * aeval x P) (v : Fin n → k) :
    orbitForm G i y (algebraMap k M ∘ v) = c * orbitForm G i x (algebraMap k M ∘ v) := by
  have hh (P : MvPolynomial (Fin n) k) (hp : P ∈ Submodule.span k (↑S : Set _)) :
      aeval y P = c * aeval x P := by
    induction hp using Submodule.span_induction with
    | mem p hp => exact he p hp
    | zero => simp
    | add p q _ _ hp hq => rw [map_add,map_add,hp,hq,mul_add]
    | smul a p _ hp => rw [map_smul,map_smul,hp,mul_smul_comm]
  rw [← eval_orbit_section,← eval_orbit_section]
  exact hh _ (h.2 ▸ (show orbitSection G i v ∈ orbitSystem k G i from
    Submodule.subset_span (Set.mem_range_self v)))

end Septic.Motions
