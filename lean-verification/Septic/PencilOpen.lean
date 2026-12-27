import Septic.CurvePencil
import Septic.UltraOpen
import Septic.RelativePlanes

/-! Записка 47. Существует одно главное открытое условие на все
семь значений и семь производных, достаточное для леммы 5 и §8. -/
namespace Septic
open Filter IntermediateField
open scoped Ultra
variable {k M E : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra E M]
    {D : IntermediateField k M} {π : A7 ≃* (M ≃ₐ[E] M)} {w : Label → M} {u : M}
    {d : Derivation k M M}
variable {N : Type} [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    {a b c : M} {x : Label → M}
open Diagram

structure Diagram.Prepared (D : IntermediateField k N) (x t : Label → N)
    (U W : Form N) (z : Row N) : Prop where
  regular : RegularPencil x t U W z
  relative : RelativePairs D U W z
  full : ∃ δ : Fin 3 → Derivation k N N, NonzeroJacobians δ U W z

def HasPencil (N : Type) [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    (D : IntermediateField k M) (x t : Label → M) : Prop :=
  let j := IsScalarTower.toAlgHom k M N
  ∃ U W z, Prepared (D.map j) (j ∘ x) (j ∘ t) U W z

theorem CurveChoice.open_pencil (N : Type) [Field N] [Algebra M N] [Algebra k N]
    [IsScalarTower k M N] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k M = 3) (hd : Algebra.trdeg k D = 1)
    (hu : u ∈ D) (hn : Transcendental k u)
    (π : A7 ≃* (M ≃ₐ[E] M)) (w : Label → M) (d : Derivation k M M) :
    ∃ p : MvPolynomial (Label ⊕ Label) M, p ≠ 0 ∧
      ∀ s : CurveChoice π D w u d, MvPolynomial.eval (curveJet d s.t) p ≠ 0 →
        HasPencil N D x s.t := by
  let j := IsScalarTower.toAlgHom k M N
  letI : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  apply ultra_open (fun s : CurveChoice π D w u d => curveJet d s.t) (fun s => HasPencil N D x s.t)
  intro L hL
  have hh : Sum.elim (values L) (speeds L) =
      ultraTuple L (fun s => curveJet d s.t) := by funext l; cases l <;> rfl
  rw [← hh] at hL
  obtain ⟨δ,h⟩ := pencil N hi hx he hn hL
  have hD : Algebra.trdeg k (D.map j) = 1 := (D.equivMap j).trdeg_eq.symm.trans hd
  have ho : Transcendental k (j u) := fun h => hn ((isAlgebraic_algHom_iff j j.injective).mp h)
  filter_upwards [h] with s hs
  obtain ⟨U,W,z,hr,hj,hq⟩ := hs
  exact ⟨U,W,z,hr,hq.relative hD ⟨u,hu,rfl⟩ ho,δ,hj⟩

end Septic
