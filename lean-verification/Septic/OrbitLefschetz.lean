import Septic.OrbitProfiles

/-! Записка 19, §§6–8. Численные отсечения, вычисление в
ℤ[X]/(1+X+⋯+X⁶) и использование коэффициента при √(-7)
в равенстве Лефшеца. Само равенство на когомологиях не выводится. -/
namespace Septic.OrbitLefschetz

/-- S есть сумма вкладов 1260(1-1/e), 2 ≤ e ≤ 7. -/
theorem range_of_profiles (q n g S : Nat) (gmin : 2 ≤ g) (gmax : g < q + 773)
    (lo : 630*n ≤ S) (hi : S ≤ 1080*n)
    (hurwitz : g + 2519 = 2520*q + S) :
    (q = 0 ∧ (n = 3 ∨ n = 4 ∨ n = 5)) ∨ (q = 1 ∧ n = 1) := by
  omega

abbrev Vec := List Int
def idx := List.range 7
def same (v w : Vec) : Bool :=
  v.length == 7 && w.length == 7 && idx.all fun i => v[i]! - w[i]! == v[0]! - w[0]!

def prod (v w : Vec) : Vec :=
  idx.map fun r => (idx.map fun i => v[i]! * w[(r+7-i)%7]!).sum

def gauss : Vec := [0,1,1,-1,1,-1,-1]
def den (j : Nat) : Vec := idx.map fun i => if i = 0 then 1 else if i = j then -1 else 0
/-- Коэффициенты 7/(1-X^j). -/
def numerator (j : Nat) : Vec :=
  idx.map fun i => -Int.ofNat ((idx.filter fun b => j*b%7 == i).sum)

def total : Vec :=
  idx.map fun i => 2 * ((numerator 1)[i]! + (numerator 2)[i]! + (numerator 4)[i]!)

theorem cyclotomic :
    same (prod gauss gauss) [-7,0,0,0,0,0,0] = true ∧
    ([1,2,4].all fun j => same (prod (numerator j) (den j)) [7,0,0,0,0,0,0]) = true ∧
    same total (idx.map fun i => 7 * ((if i = 0 then 3 else 0) + gauss[i]!)) = true := by
  decide +kernel

open SevenCharacters
/-- При переходе от голоморфных форм к H¹(O) две кратности меняются местами.
Знак справа учитывает оба выбора класса семёрки. -/
def twiceTrace (a b : Nat) (r : Int) : Pair :=
  add (r,0) (add (scale (Int.ofNat b) table[2]![7]!) (scale (Int.ofNat a) table[3]![7]!))

theorem both_tens (a b : Nat) (r : Int) (s : Int) (hs : s = 1 ∨ s = -1)
    (h : add (twiceTrace a b r) (3,s) = (2,0)) (hc : a+b = 3) :
    ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ 136+7*(81+10) = 773 ∧ 2*773 = 1546 := by
  have hi := congrArg Prod.snd h
  change (0 : Int) + ((b : Int)*1+(a : Int)*(-1)) + s = 0 at hi
  exact OrbitProfiles.refinement a b hc (by omega)

theorem rank_two (d m c v q h : Nat) (hd : 5 ≤ d) (hu : d ≤ 3^(m-c))
    (hc : 1 ≤ c) (hv : 6 ≤ v) (hq : m*v ≤ q) (hh : 2*q ≤ h) :
    3 ≤ m ∧ 18 ≤ q ∧ 36 ≤ h := by
  have hm : 3 ≤ m := by
    apply Classical.byContradiction
    intro ht
    have he : m-c = 0 ∨ m-c = 1 := by omega
    rcases he with he | he <;> rw [he] at hu <;> simp at hu <;> omega
  have hm' := Nat.mul_le_mul hm hv
  omega

end Septic.OrbitLefschetz
