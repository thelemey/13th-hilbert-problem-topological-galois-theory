import Septic.PrimeSwap
import Septic.CoverRoots

/-! Поля функций одной переменной с группами S_p для сколь угодно
больших простых p. Параметр один и тот же для всех p. -/
namespace Septic.Curve
open Equiv IntermediateField Polynomial Module
open scoped IntermediateField PowerSeries

variable {m : ℕ}

theorem symmetric_gal (k F : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [Algebra k⟦X⟧ F] [IsScalarTower k k⟦X⟧ F]
    [IsFractionRing k⟦X⟧ F] (hm : 0 < m) (hp : (m+2).Prime) :
    let t := parameter k F
    Nonempty ((cover m (AdjoinSimple.gen k t)).Gal ≃* Perm (Slots m)) := by
  intro t
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨y,σ,hi,hr,hs⟩ := cover_roots k F hm
  have hd : (cover m (AdjoinSimple.gen k t)).natDegree = Fintype.card (Slots m) := by
    rw [slots_card,natDegree,cover_degree]
    rfl
  have he : (interchange m).IsSwap := ⟨none,some none,by simp,rfl⟩
  exact symmetric_of_swap (cover_irreducible hm (parameter_transcendental k F))
    hd (by rwa [slots_card]) hi hr _ he σ hs

abbrev SeriesField (k : Type) [Field k] := FractionRing k⟦X⟧

noncomputable abbrev origin (k : Type) [Field k] := parameter k (SeriesField k)

noncomputable abbrev line (k : Type) [Field k] := k⟮origin k⟯

theorem symmetric_extension (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hm : 0 < m) (hp : (m+2).Prime) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (line k) L),
      FiniteDimensional (line k) L ∧ IsGalois (line k) L ∧
        Nonempty ((L ≃ₐ[line k] L) ≃* Perm (Slots m)) := by
  letI : CharZero (SeriesField k) :=
    charZero_of_injective_algebraMap (algebraMap k (SeriesField k)).injective
  let p := cover m (AdjoinSimple.gen k (origin k))
  have hi : Irreducible p := cover_irreducible hm (parameter_transcendental k (SeriesField k))
  exact ⟨p.SplittingField,inferInstance,inferInstance,inferInstance,
    IsGalois.of_separable_splitting_field hi.separable,symmetric_gal k (SeriesField k) hm hp⟩

end Septic.Curve
