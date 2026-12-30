import Septic.QuarticTraces
import Septic.QuarticCheck29

/-! Записка 63, §2. Связь между тремя следовыми уравнениями и h.
Сначала u=X, v=V(X), w=W(X) подставляются в q без редукции по h.
Затем сравниваются все коэффициенты с h, умноженным на явное частное. -/
namespace Septic.QuarticSubstitution
open QuarticCheck53 (Poly mul add power scale)
open QuarticTraces (Input Mon mons)

def term (V W : Poly) (M : Mon) (a : Nat) : Poly :=
  let (i,j,k) := M
  List.replicate i 0 ++ scale a (mul (power V j) (power W k))

def substitute (V W : Poly) (d : Nat) (q : List Nat) : Poly :=
  ((mons d).zipWith (term V W) q).foldr add []

def valid (D : Input) (h V W : Poly) (d : Nat) (quotient : Poly) : Bool :=
  let q := D.equations[d-2]!
  q.length == (mons d).length && h.length == 25 && h.getLast? == some 1 &&
    QuarticCheck29.congr D.modulus (substitute V W d q) (mul h quotient)

end Septic.QuarticSubstitution
