import Septic.QuarticTraces
import Septic.QuarticCheck29

/-! Записка 63, §2. В степени 7 моном кодируется индексом 8i+j.
Произведение мономов при суммарной степени ≤ 7 складывает индексы.
Сложение и умножение на скаляр выполняются по коэффициентам. -/
namespace Septic.QuarticTop
open QuarticTraces (Mon Input homogeneous)
open QuarticCheck53 (Poly scale add)

def index (e : Mon) := 8*e.1 + e.2.1

def basis (e : Mon) : Poly := List.replicate (index e) 0 ++ [1]

def top (D : Input) (d : Nat) : Poly :=
  let coeffs := D.equations[d-2]!
  ((homogeneous d).zipWith (fun e a => scale a (basis e)) coeffs).foldr add []

def rows (D : Input) : List Poly :=
  [2,3,4].flatMap fun d =>
    (homogeneous (7-d)).map fun e => List.replicate (index e) 0 ++ top D d

def combine (A : List Poly) (w : List Nat) : Poly :=
  (w.zipWith scale A).foldr add []

def verify (D : Input) (p : Nat) (ws : List (List Nat)) : Bool :=
  let A := rows D
  A.length == 46 && ws.length == 36 &&
    ((homogeneous 7).zipWith (fun e w =>
      w.length == 46 && QuarticCheck29.congr p (combine A w) (basis e)) ws).all id

theorem distinct :
    ((homogeneous 7).map index).eraseDups.length = 36 := by
  decide +kernel

/-- Все 46 строк получаются сложением показателей без наложения
разных мономов одной и той же степени. -/
theorem shifts :
    ([2,3,4].all fun d =>
      (homogeneous (7-d)).all fun a =>
        (homogeneous d).all fun b =>
          let c := (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)
          (homogeneous 7).contains c && index c == index a + index b) = true := by
  decide +kernel

end Septic.QuarticTop
