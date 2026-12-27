import Septic.PlaneNormals
import Septic.JacobianIndependence
import Septic.CurveConstants

/-! Записка 47, лемма 5. Независимость на плоскости du = 0
даёт независимость над всем полем кривой. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
open IntermediateField
variable {D : IntermediateField k M} {u p q : M}

theorem independent_pair_over_curve [CharZero k] [CharZero M] [IsAlgClosed k]
    (hd : Algebra.trdeg k D = 1) (hu : u ∈ D) (hn : Transcendental k u)
    (h : pairing (gradientRow d u) (normal (gradientRow d p) (gradientRow d q)) ≠ 0) :
    AlgebraicIndependent D ![p,q] := by
  have hh : AlgebraicIndependent k ![u,p,q] := independent_of_jacobian (d := d) h
  have ho : u ∉ (⊥ : IntermediateField k M) := by
    intro he
    obtain ⟨y,rfl⟩ := mem_bot.mp he
    exact hn (isAlgebraic_algebraMap y)
  obtain ⟨e,he⟩ := coordinates_of_independent hh
  have hk (i : Fin 2) : e i.succ u = 0 := (he 0 i.succ).trans (if_neg (by fin_cases i <;> decide))
  let δ (i : Fin 2) := overConstants (e i.succ) D (curve_killed D hd hu ho _ (hk i))
  refine independent_of_coordinates ⟨δ,?_⟩
  intro i l
  have hy : ![u,p,q] i.succ = ![p,q] i := by fin_cases i <;> rfl
  change e l.succ (![p,q] i) = _
  simp only [← hy,he,Fin.succ_inj]

structure RelativePairs (D : IntermediateField k M) (U W : Form M) (z : Row M) : Prop where
  s : ∀ i, AlgebraicIndependent D (chart (member U W (z i)))
  r : ∀ i, AlgebraicIndependent D (chart (transpose (member U W (z i))))
  j : ∀ i l, i ≠ l → AlgebraicIndependent D ![familyJ U W z i,familyJ U W z l]

theorem OnPlane.relative [CharZero k] [CharZero M] [IsAlgClosed k]
    (h : OnPlane d u U W z) (hd : Algebra.trdeg k D = 1)
    (hu : u ∈ D) (hn : Transcendental k u) : RelativePairs D U W z := by
  have he (A : Form M) : ![chart A 0,chart A 1] = chart A := by funext l; fin_cases l <;> rfl
  constructor
  · intro i
    rw [← he]
    exact independent_pair_over_curve (d := d) hd hu hn (h.s i)
  · intro i
    rw [← he]
    exact independent_pair_over_curve (d := d) hd hu hn (h.r i)
  · exact fun i l hil => independent_pair_over_curve (d := d) hd hu hn (h.j i l hil)

end Septic.Diagram
