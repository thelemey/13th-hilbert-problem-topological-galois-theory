import Septic.QuarticMotionInputRatios
import Septic.QuarticMotionInputUniform
import Septic.QuarticMotionDifferenceLimit

/-! Записка 62. §8. Рациональное поле вычетов ограничения на L. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}
variable {l : Label} [Algebra k (Resid V)]

variable [CharZero M] [CharZero (Resid V)]

set_option maxHeartbeats 800000 in
theorem input_residues (hr : OverBase V (algebraMap k (Resid V)))
    (hx : RootLabels A B Z' X)
    (hj : ∀ i, Jet (algebraMap k (Resid V)) c (X i) (t i) (d i))
    (hc : (univ.image (algebraMap k (Resid V) ∘ t)).card = 4)
    (hb : BlockSums (algebraMap k (Resid V) ∘ t) d)
    (hi : d i ≠ 0) (hh : AlgebraicIndependent k (twoRatios d i j l)) :
    let T := chartField X t i j l
    let L := (septicField k A B Z' X).restrictScalars k
    ∃ σ : T →ₐ[k] Resid V, Uniform σ.toRingHom (increment X t i) (adjoin T (Set.range X)) ∧
      {s | ∃ x ∈ L, Reduces V x s} =
        (adjoin k (Set.range (twoRatios d i j l)) : Set (Resid V)) := by
  intro T L
  obtain ⟨hn,σ,hσ,he⟩ := ratio_specialization hr hj hi hh
  let a := algebraMap k T ∘ t
  have ha : σ.toRingHom ∘ a = algebraMap k (Resid V) ∘ t :=
    funext fun m => σ.commutes (t m)
  have hg (m : Label) : Reduces V (X m) (σ.toRingHom (a m)) := by
    rw [show σ.toRingHom (a m) = algebraMap k (Resid V) (t m) from congrFun ha m]
    exact (hj m).value
  have ht (m : Fin 2) : twoRatios (increment X t) i j l m ∈ T :=
    subset_adjoin k _ (Set.mem_range_self m)
  have hu : Uniform σ.toRingHom (increment X t i) (adjoin T (Set.range X)) := by
    refine input_uniform (ρ:=σ.toRingHom) (t:=a) (i:=i) (j:=j) (l:=l) hσ hg (input_product hx)
      (hamilton_powers (septic_hamilton hx)) (by rw [ha];exact hc) (d:=d)
      (by rw [ha];exact hb) hi hh hn ?_ ?_
    · exact ⟨⟨_,ht 0⟩,(div_mul_cancel₀ _ hn).symm⟩
    exact ⟨⟨_,ht 1⟩,(div_mul_cancel₀ _ hn).symm⟩
  refine ⟨σ,hu,?_⟩
  have hl : (adjoin T (Set.range X)).restrictScalars k = L :=
    (chart_generates X t i j l).trans (marked_field k hx).symm
  rw [← hl,← he]
  exact hu.residues

end Septic.QuarticMotion
