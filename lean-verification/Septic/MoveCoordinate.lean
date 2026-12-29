import Septic.RootMotion
import Septic.CrossRank

/-! Записка 50. Все трансцендентные элементы сопряжены в алгебраически замкнутом поле. -/
namespace Septic.Descent
open Finset
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

theorem move_transcendental [IsAlgClosed M] {x y : M}
    (hx : Transcendental k x) (hy : Transcendental k y) :
    ∃ σ : M ≃ₐ[k] M, σ x = y := by
  obtain ⟨S,hs,hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndependent k ((↑) : ({x} : Set M) → M) from
      algebraicIndependent_unique_type_iff.mpr hx)
  obtain ⟨T,ht,hc⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndependent k ((↑) : ({y} : Set M) → M) from
      algebraicIndependent_unique_type_iff.mpr hy)
  let a : S := ⟨x,hs rfl⟩
  let b : T := ⟨y,ht rfl⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (hb.cardinalMk_eq hc)
  let f := e.trans (Equiv.swap (e a) b)
  obtain ⟨σ,hσ⟩ := extend_between_bases hb (hc.comp_equiv f)
  exact ⟨σ,(hσ a).trans (by simp [f,b])⟩

theorem many_conjugates [IsAlgClosed M] [CharZero M] {x : M}
    (hx : Transcendental k x) (n : ℕ) :
    ∃ σ : Fin n → M ≃ₐ[k] M, Function.Injective (fun i => σ i x) := by
  have ht (i : Fin n) : Transcendental k (x + (i.val : M)) := by
    intro he
    have hi : IsAlgebraic k (i.val : M) := by
      simpa only [map_natCast] using isAlgebraic_algebraMap (A := M) (i.val : k)
    exact hx (by simpa using he.sub hi)
  choose σ hσ using fun i => move_transcendental hx (ht i)
  refine ⟨σ,fun i j he => Fin.ext ?_⟩
  simp only [hσ,add_right_inj,Nat.cast_inj] at he
  exact he

end Septic.Descent
