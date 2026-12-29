import Septic.MonodromyAgreement
import Septic.TwoExternal
import Septic.SubfieldFG
import Septic.DoubleGenus

/-! Записка 53. Две независимые общие формы дают собственное подполе кривой при различных вложениях. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}

theorem agreement_curve (h : CurveField k M) (hs : Transcendental k s)
    (hm : s ∈ agreement u v) : CurveField k (agreement u v) := by
  let E := agreement u v
  have he : k⟮s⟯ ≤ E := adjoin_simple_le_iff.mpr hm
  refine ⟨top_fg (subfield_fg h.fg E),le_antisymm ?_ ?_⟩
  · exact (trdeg_le_of_injective E.val E.val.injective).trans h.trdeg.le
  · exact (trdeg_trans_simple hs).ge.trans
      (trdeg_le_of_injective (inclusion he) (inclusion he).injective)

theorem agreement_proper (hn : u ≠ v) :
    ¬ Function.Surjective (algebraMap (agreement u v) M) := by
  intro hh
  apply hn
  apply AlgHom.ext
  intro z
  obtain ⟨y,rfl⟩ := hh z
  exact y.property

variable [CharZero k] [CharZero M] [CharZero X] [IsAlgClosed k]
    {ι : Type} {f : ι → M}

omit [CharZero k] [CharZero M] in
theorem two_common (h : CurveField k M) (hs : Transcendental k s) (hd : d s ≠ 0)
    (hi : LinearIndependent k f) (he : ∀ i, pull d u s (f i) = pull d v s (f i))
    {i j : ι} (hij : i ≠ j) : CurveField k (agreement u v) :=
  agreement_curve h (ratio_trans hi hij) (ratio_mem hs hd (hi.ne_zero j) (he i) (he j))

omit [CharZero X] in
theorem agreement_bound (h : CurveField k M) (hn : u ≠ v)
    (hc : CurveField k (agreement u v)) :
    2 * gapGenus k (agreement u v) ≤ gapGenus k M + 1 :=
  (hc.double_bound h (agreement_proper hn)).2

end Septic.Monodromy
