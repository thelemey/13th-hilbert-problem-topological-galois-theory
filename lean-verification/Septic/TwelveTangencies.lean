/-! Записка 10, §§4–6. Буквы 0,1,2 обозначают α,β,γ.
Каждый из двенадцати нулей отвечает паре листов. -/
namespace Septic.Tangencies

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [0,1,2].flatMap fun i => (words n).map (i :: ·)

def nodes := (words 4).filter fun a => a.count 0 == 2 && a.count 1 == 1 && a.count 2 == 1

def picked := nodes.filter fun a => a.head? == some 1

theorem twelve : nodes.length = 12 ∧ nodes.eraseDups.length = 12 ∧
    picked = [[1,0,0,2],[1,0,2,0],[1,2,0,0]] ∧
    2 * (nodes.length - picked.length) = 18 := by decide +kernel

/-- Первая ненулевая вариация при струях из §6. -/
def color (a : List Nat) : Nat :=
  if a[0]? != some 0 then 0 else if a[1]? != some 1 then 1 else 2

def colors := nodes.map color

theorem sizes : colors.count 0 = 6 ∧ colors.count 1 = 4 ∧ colors.count 2 = 2 := by
  decide +kernel

/-- Координаты показателей при подстановке u=xt⁴, v=yt⁵, w=yt⁶. -/
def exps (a b c : Int) := (a,b+c,4*a+5*b+6*c)
def recover (x y t : Int) := (x,4*x+6*y-t,t-4*x-5*y)

theorem lattice (a b c : Int) :
    (let (x,y,t) := exps a b c; recover x y t) = (a,b,c) ∧
    (let (x,y,t) := recover a b c; exps x y t) = (a,b,c) := by
  change (a,4*a+6*(b+c)-(4*a+5*b+6*c),4*a+5*b+6*c-4*a-5*(b+c)) = (a,b,c) ∧
    (a,4*a+6*b-c+(c-4*a-5*b),4*a+5*(4*a+6*b-c)+6*(c-4*a-5*b)) = (a,b,c)
  constructor
  · exact Prod.ext rfl (Prod.ext (by dsimp; omega) (by dsimp; omega))
  · exact Prod.ext rfl (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem higher (a b c : Nat) (h : 2 ≤ a+b+c) : 8 ≤ 4*a+5*b+6*c := by omega

abbrev Bits := Bool × Bool × Bool
def patterns : List Bits := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => [false,true].map fun c => (a,b,c)
def add (u v : Bits) : Bits := (u.1 ^^ v.1, u.2.1 ^^ v.2.1, u.2.2 ^^ v.2.2)
def bit (u : Bits) (i : Nat) := if i = 0 then u.1 else if i = 1 then u.2.1 else u.2.2
def support (u : Bits) := colors.map (bit u)
def flip (u : Bits) (a : List Nat) (side : Bool) := side ^^ bit u (color a)

theorem group_law (u v : Bits) (a : List Nat) (side : Bool) :
    flip (add u v) a side = flip v a (flip u a side) := by
  simp only [flip, bit, add]
  split <;> first | exact (Bool.xor_assoc _ _ _).symm | skip
  split <;> exact (Bool.xor_assoc _ _ _).symm

theorem all_patterns (u : Bits) : u ∈ patterns := by
  obtain ⟨x,y,z⟩ := u
  cases x <;> cases y <;> cases z <;> decide +kernel

/-- Восемь различных перестановок пар листов, каждая чётная. -/
theorem faithful_even :
    patterns.length = 8 ∧ (patterns.map support).eraseDups.length = 8 ∧
    (patterns.map fun u => (support u).count true) = [0,2,4,6,6,8,10,12] ∧
    (patterns.all fun u => (support u).count true % 2 == 0) = true := by
  decide +kernel

end Septic.Tangencies
