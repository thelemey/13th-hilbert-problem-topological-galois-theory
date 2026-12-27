import Septic.SpecializedPencil
import Septic.UltraExtension
import Septic.DerivativeEvaluation

/-! Записка 47. Специализируем в алгебраическом замыкании.
Одна правая семёрка для всех условий выбирается в исходном поле. -/
namespace Septic
open Filter IntermediateField
open scoped Ultra
variable {k M E : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra E M]
    {D : IntermediateField k M} {π : A7 ≃* (M ≃ₐ[E] M)} {w : Label → M} {u : M}
    {d : Derivation k M M}
variable {N : Type} [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    [CharZero k] [CharZero M] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    {a b c : M} {x : Label → M}
open Diagram

theorem CurveChoice.pencil (N : Type) [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    [IsAlgClosed N] [Algebra.IsAlgebraic M N] (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (he : Algebra.trdeg k M = 3) (hu : Transcendental k u)
    {L : Ultrafilter (CurveChoice π D w u d)}
    (hg : AlgebraicIndependent M (Sum.elim (values L) (speeds L))) :
    let j := algebraMap M N
    ∃ δ : Fin 3 → Derivation k N N,
      ∀ᶠ s in (L : Filter (CurveChoice π D w u d)), ∃ U W z,
        RegularPencil (j ∘ x) (j ∘ s.t) U W z ∧ NonzeroJacobians δ U W z ∧
        OnPlane δ (j u) U W z := by
  intro j
  let t (s : CurveChoice π D w u d) := j ∘ s.t
  let v (s : CurveChoice π D w u d) := j ∘ d ∘ s.t
  have hh : AlgebraicIndependent N (Sum.elim (ultraTuple L t) (ultraTuple L v)) := by
    have hh : Sum.elim (ultraTuple L t) (ultraTuple L v) =
        ultraEmbedding L M N ∘ Sum.elim (values L) (speeds L) := by
      funext i; cases i <;> rfl
    rw [hh]
    exact ultra_extend hg
  have hp : ![j a,j b,j c] = j ∘ ![a,b,c] := by funext l; fin_cases l <;> rfl
  have hi' : AlgebraicIndependent k ![j a,j b,j c] := by
    rw [hp]
    exact ((IsScalarTower.toAlgHom k M N).algebraicIndependent_iff j.injective).mpr hi
  have hN : Algebra.trdeg k N = 3 := (trdeg_algebraic_top k M N).trans he
  have hu' : Transcendental k (j u) := fun h =>
    hu ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k M N) j.injective).mp h)
  obtain ⟨e,he'⟩ := coordinates_of_independent hi
  let δ (i) := prolong N (e i)
  have hc (i y) : δ i (j y) = j (e i y) := prolong_spec (e i) _
  refine ⟨δ,specialized_pencil hi' (hx.map j) hN hu' hh δ ?_ ?_⟩
  · intro i l
    rw [hp,Function.comp_apply,hc,he',apply_ite j,map_one,map_zero]
  · intro s i l
    change δ i (j (s.t l)) = j (d (s.t l)) * δ i (j u)
    rw [hc,hc,s.chain,map_mul]

end Septic
