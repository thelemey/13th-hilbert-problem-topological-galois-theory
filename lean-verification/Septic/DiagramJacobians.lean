import Septic.DiagramSample

/-! Записка 47. Аффинные координаты двух нормалей, все семь
различных промежуточных значений и двенадцать определителей. -/
namespace Septic.Diagram.Sample

def gradient (a : Row J) : Form F := fun i => (a i).snd

def kernelRows (s : Fin 3 → Fin 2 → J) : Form F :=
  fun i => normal (s i 0).snd (s i 1).snd

def pairRows (i j l : Fin 3) : Form F := ![(jValues i).snd,(jValues j).snd,(muValues l).snd]

theorem s_chart : ∀ i, (rowNormal (forms i) 2).fst ≠ 0 ∧
    ((rowNormal (forms i) 1)^2 - rowNormal (forms i) 0 * rowNormal (forms i) 2).fst ≠ 0 ∧
    ∀ a : Fin 2, sCoords i a * rowNormal (forms i) 2 = rowNormal (forms i) a.castSucc :=
  by decide +kernel

theorem r_chart : ∀ i, (rowNormal (transpose (forms i)) 2).fst ≠ 0 ∧
    ((rowNormal (transpose (forms i)) 1)^2 -
      rowNormal (transpose (forms i)) 0 * rowNormal (transpose (forms i)) 2).fst ≠ 0 ∧
    ∀ a : Fin 2, rCoords i a * rowNormal (transpose (forms i)) 2 =
      rowNormal (transpose (forms i)) a.castSucc := by decide +kernel

theorem distinct_values : ∀ i a b, a ≠ b →
    (quad (forms i 0) (t a) * quad (forms i 1) (t b) -
     quad (forms i 0) (t b) * quad (forms i 1) (t a)).fst ≠ 0 := by decide +kernel

theorem determinants :
    determinant (gradient jValues) = 350 ∧
    determinant (kernelRows sCoords) = 654 ∧
    determinant (kernelRows rCoords) = 755 := by decide +kernel

def additional : Form F := ![![645,660,506],![792,104,39],![79,771,469]]

theorem additional_minors : ∀ l, determinant (pairRows 0 1 l) = additional 0 l ∧
    determinant (pairRows 0 2 l) = additional 1 l ∧
    determinant (pairRows 1 2 l) = additional 2 l := by decide +kernel

theorem minors_ne : ∀ i j l, i ≠ j → determinant (pairRows i j l) ≠ 0 := by decide +kernel

end Septic.Diagram.Sample
