import Septic.ThreeTargets
import Septic.MoveCoordinate
import Septic.QuadraticExtension
import Septic.FiniteFrame

/-! Записка 50. При отсутствии шести совпадений все двойные отношения цели алгебраичны над полем источников. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

theorem fixed_marks (σ : M ≃ₐ[D] M) (ht : ∀ i, t i ∈ D) :
    σ.toRingEquiv.toRingHom ∘ t = t := by
  funext i
  exact σ.commutes (⟨t i,ht i⟩ : D)

theorem normalized_image (σ : M ≃ₐ[D] M) (t : Label → M) (i : Label) :
    normalized (σ ∘ t) i = σ (normalized t i) := by
  simp only [normalized,cross,Function.comp_apply,map_div₀,map_mul,map_sub]

theorem NoSix.algebraic [CharZero M] [IsAlgClosed M] (h : NoSix t u)
    (ht : Function.Injective t) (hu : Function.Injective u) (hz : Function.Injective z)
    (hl : QuadMap t z) (hr : QuadMap u z) (ht' : ∀ i, t i ∈ D) (hu' : ∀ i, u i ∈ D)
    (i : Label) : IsAlgebraic D (normalized z i) := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := many_conjugates (show Transcendental D (normalized z i) from hn) 4
  let Z (j : Fin 4) := σ j ∘ z
  have ha : Outputs t u Z := by
    refine ⟨fun j => (σ j).injective.comp hz,fun j => ?_,fun j => ?_,fun j l he => ?_⟩
    · have hq := hl.map (σ j).toRingEquiv.toRingHom
      rw [fixed_marks (σ j) ht'] at hq
      exact hq
    · have hq := hr.map (σ j).toRingEquiv.toRingHom
      rw [fixed_marks (σ j) hu'] at hq
      exact hq
    apply hσ
    change σ j (normalized z i) = σ l (normalized z i)
    rw [← normalized_image,← normalized_image]
    exact congrFun he.normalized_eq.symm i
  exact absurd (ha.three ht hu h) (by decide)

theorem six_of_rank [CharZero M] [IsAlgClosed M]
    (ht : Function.Injective t) (hu : Function.Injective u) (hz : Function.Injective z)
    (hl : QuadMap t z) (hr : QuadMap u z) (ht' : ∀ i, t i ∈ D) (hu' : ∀ i, u i ∈ D)
    (hd : Algebra.trdeg k D ≤ 2) (hx : 3 ≤ crossRank k z) :
    ∃ f : Quarter.Frame M, 6 ≤ (matched f t u).card := by
  by_contra! h
  have hs : NoSix t u := fun f => Nat.le_of_lt_succ (h f)
  have hc := rank_bound (k := k) (x := z) (algebraicClosure D M)
    (fun i => mem_algebraicClosure_iff.mpr (hs.algebraic ht hu hz hl hr ht' hu' i))
  rw [trdeg_eq_zero (R := D),add_zero] at hc
  have := hx.trans (hc.trans hd)
  norm_num at this

end Septic.Descent
