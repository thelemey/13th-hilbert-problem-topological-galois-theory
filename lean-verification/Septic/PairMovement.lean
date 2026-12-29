import Septic.PairFiber
import Septic.SepticThreeArrows

/-! Записка 49, §§5–7. Движение поля кривой D и инвариантов μ
на каждом из трёх слоёв. Исходные данные берутся из записки 47. -/
namespace Septic
open IntermediateField Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q r : M} {x t : Label → M}
    {U W : Form M} {z : Row M} {D : IntermediateField k M}

theorem moving_in_subfield (hi : AlgebraicIndependent D ![p,q]) (hr : r ∈ D)
    (ht : Transcendental k r) : Transcendental (pairBase k p q) r := by
  have hg : Set.range ![r] ⊆ Set.range (algebraMap D M) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    exact ⟨⟨_,hr⟩,rfl⟩
  have hh := (algebraicIndependent_iff_transcendental.mpr ht).sumElim_of_tower hg hi
  let e : Fin 3 → Fin 2 ⊕ Fin 1 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
  have he : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e]
  apply pair_moving
  have heq : ![p,q,r] = Sum.elim ![p,q] ![r] ∘ e := by funext i; fin_cases i <;> rfl
  rw [heq]
  exact hh.comp _ he

theorem pair_independent (hi : AlgebraicIndependent k ![p,q,r]) :
    AlgebraicIndependent k ![p,q] := by
  have he : ![p,q] = ![p,q,r] ∘ Fin.castSucc := by funext i; fin_cases i <;> rfl
  rw [he]
  exact hi.comp _ (Fin.castSucc_injective _)

theorem Diagram.Prepared.fiber_movement [CharZero M] (h : Prepared D x t U W z)
    (hm : Algebra.trdeg k M = 3) (hx : crossRank k x = 3) (i l : Fin 3) (hil : i ≠ l) :
    let B := pairBase k (familyJ U W z i) (familyJ U W z l)
    Algebra.trdeg k B = 2 ∧ Algebra.trdeg B M = 1 ∧ algebraicClosure B M = ⊥ ∧
    (∀ u ∈ D, Transcendental k u → Transcendental B u) ∧
    (∀ n, Transcendental B (familyMu U W z n)) ∧
    ∃ m, Transcendental B (normalized x m) := by
  intro B
  obtain ⟨_,hj⟩ := h.full
  obtain ⟨hb,hd,hc⟩ := pair_fiber (pair_independent (hj.marked i l i hil)) hm
  exact ⟨hb,hd,hc,fun _ hu hn => moving_in_subfield (h.relative.j i l hil) hu hn,
    fun n => pair_moving (hj.marked i l n hil),cross_moving B hb hx⟩

end Septic
