import Septic.GenusOnePoles

/-! Записка 50. Соотношение между двумя функциями с полюсом шестого порядка и пятью младшими членами. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

variable {u : Fin 5 → M} {b : Fin 5 → ℕ}

theorem six_independent (hv : CurvePlace F v) (hx : SinglePole F v 6 x)
    (hu : ∀ i, SinglePole F v (b i) (u i))
    (hb : ∀ i, b i < 6) (hi : Function.Injective b) :
    LinearIndependent F (Fin.cons x u : Fin 6 → M) := by
  let c : Fin 6 → ℕ := Fin.cons 6 b
  let z : Fin 6 → M := Fin.cons x u
  have hh (i : Fin 6) : SinglePole F v (c i) (z i) := by
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hu i
  have hc : Function.Injective c := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro he
      exact False.elim ((hb _).ne he.symm)
    · intro he
      exact False.elim ((hb _).ne he)
    · exact fun he => congrArg Fin.succ (hi he)
  apply independent_orders hv (u := z) (fun i => (hh i).1)
  intro i j he
  change placeOrder v (z i) = placeOrder v (z j) at he
  rw [(hh i).2.1,(hh j).2.1] at he
  exact hc (by omega)

theorem six_relation [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hg : 0 < gapGenus F M) (hv : CurvePlace F v)
    (hx : SinglePole F v 6 x) (hy : SinglePole F v 6 y)
    (hu : ∀ i, SinglePole F v (b i) (u i))
    (hb : ∀ i, b i < 6) (hi : Function.Injective b) :
    ∃ (a : F) (c : Fin 5 → F), a ≠ 0 ∧ y = a • x + ∑ i, c i • u i := by
  let z : Fin 6 → M := Fin.cons x u
  have hl : LinearIndependent F z := six_independent hv hx hu hb hi
  have hs : y ∈ Submodule.span F (Set.range z) := by
    by_contra hn
    refine six_dependence h hg hv ?_ (linearIndependent_fin_cons.mpr ⟨hl,hn⟩)
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨6,le_rfl,hy⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ⟨6,le_rfl,hx⟩
      | succ i => exact ⟨_,(hb i).le,hu i⟩
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hs
  rw [Fin.sum_univ_succ] at hf
  let c := fun i : Fin 5 => f i.succ
  have he : y = f 0 • x + ∑ i, c i • u i := hf.symm
  refine ⟨_,_,?_,he⟩
  intro hn
  rw [hn,zero_smul,zero_add] at he
  have hi' := (linearIndependent_fin_cons.mp (six_independent hv hy hu hb hi)).2
  exact hi' ((Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c,he.symm⟩)

end Septic.Descent
