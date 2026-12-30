import Septic.QuarticMotionGeneralJets
import Septic.QuarticMotionRegularMix

/-! Записка 62. §7. Все четыре координаты ориентированной базы допускают замену на их пределы. -/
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
variable {F E : IntermediateField k M}
variable [CharZero k] [CharZero M]

omit [CharZero k] [CharZero M] in
theorem base_mixing (F : IntermediateField k M) (h : OverBase V r)
    (hA : Jet r c A ((sevenPolynomial t).coeff 3) 0)
    (hB : Jet r c B ((sevenPolynomial t).coeff 2) 0)
    (hZ : Jet r c Z' ((sevenPolynomial t).coeff 1) 0) (hδ : Jet r c (delta X) 0 0) :
    ∀ l, ![A,B,Z',delta X] l ∈ mixRing V c F := by
  intro l
  fin_cases l
  · exact mix_constant F h hA
  · exact mix_constant F h hB
  · exact mix_constant F h hZ
  exact mix_constant F h hδ

theorem Limits.mixing_data (h : Limits (ρ.comp (algebraMap k (constants D))) X U W Z t p)
    (hx : RootLabels A B Z' X) (hi : i ≠ j) (ht : t i = t j) (hρ : Preserves D V ρ)
    (hg : Realizes k (values X (quartic U W Z)))
    (hy : Function.Injective (values X (quartic U W Z)))
    (hr : 2 ≤ affRank k (values X (quartic U W Z)) 0 1)
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0) :
    letI : Algebra k (Resid V) := (ρ.comp (algebraMap k (constants D))).toAlgebra
    ∃ (c : M) (b : Fin 3 → Resid V), Big k b ∧
      (∀ l, Jet (algebraMap k (Resid V)) c (![U,W,Z] l) (p l) (b l)) ∧
      ∀ (F : IntermediateField k M) l, ![A,B,Z',delta X] l ∈ mixRing V c F := by
  letI : CharZero (Resid V) := residue_charZero ρ
  letI : Algebra k (Resid V) := (ρ.comp (algebraMap k (constants D))).toAlgebra
  let σ : constants D →ₐ[k] Resid V := ⟨ρ,fun _ => rfl⟩
  obtain ⟨c,d,b,e,_,_,_,_,hb,_,hA,hB,hZ,hδ,hu,_⟩ :=
    h.general_jets hx hi ht σ hρ hg hy hr hs
  exact ⟨c,b,hu,hb,fun F => base_mixing F h.base hA hB hZ hδ⟩

end Septic.QuarticMotion
