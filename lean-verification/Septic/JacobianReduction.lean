import Septic.DiagramBlockMatch

/-! Записка 47. Сопоставление трёх производных, векторных
произведений и смешанных определителей. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}

def RowReduces (V : ValuationSubring M) (j : F →+* Resid V) (x : Row M) (y : Row F) : Prop :=
  ∀ i, Reduces V (x i) (j (y i))

def gradientRow (d : Fin 3 → Derivation k M M) (x : M) : Row M := fun i => d i x

theorem JetMatch.gradient (h : JetMatch V j d x X') :
    RowReduces V j (gradientRow d x) X'.snd := h.direction

variable {u v w : Row M} {U W Y : Row F}

theorem RowReduces.normal (hu : RowReduces V j u U) (hv : RowReduces V j v W) :
    RowReduces V j (Diagram.normal u v) (Diagram.normal U W) := by
  have hh (i l) : Reduces V (u i*v l-u l*v i) (j (U i*W l-U l*W i)) := by
    rw [map_sub,map_mul,map_mul]
    exact ((hu i).mul (hv l)).sub ((hu l).mul (hv i))
  intro i
  fin_cases i
  · exact hh 1 2
  · exact hh 2 0
  · exact hh 0 1

theorem RowReduces.det {A : Form M} {B : Form F} (h : ∀ i, RowReduces V j (A i) (B i)) :
    Reduces V (determinant A) (j (determinant B)) := by
  have hh (i) := (h 0 i).mul ((h 1).normal (h 2) i)
  unfold determinant
  rw [map_add,map_add,map_mul,map_mul,map_mul]
  exact ((hh 0).add (hh 1)).add (hh 2)

theorem RowReduces.det_ne {A : Form M} {B : Form F} (h : ∀ i, RowReduces V j (A i) (B i))
    (hn : determinant B ≠ 0) : determinant A ≠ 0 :=
  (RowReduces.det h).ne_zero ((map_ne_zero j).mpr hn)

theorem RowReduces.mixed (hu : RowReduces V j u U) (hv : RowReduces V j v W)
    (hw : RowReduces V j w Y) (hn : determinant ![U,W,Y] ≠ 0) :
    determinant ![u,v,w] ≠ 0 := by
  exact RowReduces.det_ne (V := V) (j := j) (fun i => by
    fin_cases i
    · exact hu
    · exact hv
    · exact hw) hn

end Septic.Diagram
