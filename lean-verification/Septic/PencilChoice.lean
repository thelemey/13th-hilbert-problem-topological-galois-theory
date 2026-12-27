import Septic.GeneralPolynomial

/-! Записка 47. Выбор в поле этапа по любому данному
сжатию с точным действием. -/
namespace Septic
open Filter IntermediateField
open scoped Ultra
variable {k M E : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra E M]
    {D : IntermediateField k M} {π : A7 ≃* (M ≃ₐ[E] M)} {w : Label → M} {u : M}
    {d : Derivation k M M}
variable {N : Type} [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    [Algebra k E] [IsScalarTower k E M] {a b c : M} {x : Label → M}
open Diagram

theorem CurveFreedom.good_choice (N : Type) [Field N] [Algebra M N] [Algebra k N]
    [IsScalarTower k M N] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    (h : CurveFreedom k π D) (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (he : Algebra.trdeg k M = 3) (hd : Algebra.trdeg k D = 1) :
    ∃ t, GoodChoice N π D x t := by
  obtain ⟨w,u,d,hw,hin,hm,hu,hn,_,hδ,_⟩ := h
  obtain ⟨q,hq,hh⟩ := general_polynomial N hi hx he hd hu hn hδ π hw hin hm
  obtain ⟨y,hy⟩ := dense_coefficients k hq
  exact ⟨_,hh y hy⟩

omit [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed N] [Algebra.IsAlgebraic M N] in
theorem recover_labels {y : Label → M} {a b c : N}
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c (algebraMap M N ∘ y))
    (hm : ∀ i, ![a,b,c] i ∈ Set.range (algebraMap M N)) :
    ∃ a b c : M, AlgebraicIndependent k ![a,b,c] ∧ RootLabels a b c y := by
  let j := IsScalarTower.toAlgHom k M N
  choose v hv using hm
  have he : j ∘ ![v 0,v 1,v 2] = ![a,b,c] := by
    funext i; fin_cases i
    · exact hv 0
    · exact hv 1
    · exact hv 2
  have ha : j (v 0) = a := hv 0
  have hb : j (v 1) = b := hv 1
  have hc : j (v 2) = c := hv 2
  have hf (z) : j (f (v 0) (v 1) (v 2) z) = f a b c (j z) := by simp [f,ha,hb,hc]
  refine ⟨v 0,v 1,v 2,AlgebraicIndependent.of_comp j (he.symm ▸ hi),
    hx.inj.of_comp,fun i => j.injective ?_,?_⟩
  · exact (hf (y i)).trans ((hx.roots i).trans (map_zero j).symm)
  · intro z hz
    obtain ⟨i,hi⟩ := hx.all (j z) (by rw [← hf,hz,map_zero])
    exact ⟨i,j.injective hi⟩

end Septic
