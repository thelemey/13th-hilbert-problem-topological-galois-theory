/-! Записка 15, §4. Все семь типов кратностей и две нормы
в каждом кубическом факторе над полем из тринадцати элементов.
Коэффициенты тройки записываются в порядке 1,z,z².
Тройка g обозначает модуль z³+g₂z²+g₁z+g₀. -/
namespace Septic.EllipticSlices
abbrev Vec := Int × Int × Int
def c (n : Int) : Vec := (n % 13,0,0)
def X : Vec := (0,1,0)
def add (a b : Vec) : Vec := ((a.1+b.1)%13,(a.2.1+b.2.1)%13,(a.2.2+b.2.2)%13)
def scale (s : Int) (a : Vec) : Vec := ((s*a.1)%13,(s*a.2.1)%13,(s*a.2.2)%13)
def shift (g a : Vec) := add (0,a.1,a.2.1) (scale (-a.2.2) g)
def mul (g a b : Vec) :=
  add (scale a.1 b) (add (scale a.2.1 (shift g b)) (scale a.2.2 (shift g (shift g b))))
def pow (g a : Vec) : Nat → Vec
  | 0 => c 1
  | n+1 => mul g a (pow g a n)

def norm (g a : Vec) : Int :=
  let b := shift g a
  let d := shift g b
  (a.1*(b.2.1*d.2.2-b.2.2*d.2.1) - b.1*(a.2.1*d.2.2-a.2.2*d.2.1) +
    d.1*(a.2.1*b.2.2-a.2.2*b.2.1)) % 13

def H (g u v : Vec) :=
  add (pow g v 3) (add (scale (-6) (mul g (pow g v 2) u))
    (add (scale 4 (mul g v (pow g u 2))) (scale 6 (pow g u 3))))

/-- В кубическом факторе по J₀ сравниваем нормы для четырёх
значений свободной переменной, включая нуль. -/
def binary : Bool :=
  let g := (2,9,10)
  let u := pow g (-2,-9,3) 5
  let v := pow g (5,19,-18) 4
  scale 108 g == (73%13,309%13,144%13) && 108%13 != (0 : Int) &&
    norm g u != 0 && H g u v == c 0 &&
    ([0,1,2,3].all fun z => norm g (add (scale z u) (scale (-1) v)) ==
      (norm g u * (z^3-6*z^2+4*z+6)) % 13)

theorem binary_check : binary = true := by decide +kernel

structure Case where
  m : Int
  n : Int
  l : Int
  g : Vec
  first : Int
  second : Int

def casesTable : List Case :=
  [⟨1,1,1,(1,1,1),12,5⟩, ⟨1,1,2,(-3,-6,4),4,5⟩,
   ⟨1,1,3,(4,-1,-2),10,5⟩, ⟨1,1,4,(2,-5,-6),4,1⟩,
   ⟨1,2,2,(1,-5,-5),1,2⟩, ⟨1,2,3,(3,-3,-4),3,8⟩, ⟨2,2,1,(-2,-1,-4),9,12⟩]

def insertSorted (a : Int) : List Int → List Int
  | [] => [a]
  | b::l => if a ≤ b then a::b::l else b::insertSorted a l

def types := casesTable.map fun r => [r.m,r.m,r.n,r.l].foldr insertSorted []

theorem exhaustive :
    ∀ a b d e : Fin 8, 0 < a.val → a.val ≤ b.val → b.val ≤ d.val → d.val ≤ e.val →
      a.val + b.val + d.val + e.val ≤ 7 →
      [Int.ofNat a.val, Int.ofNat b.val, Int.ofNat d.val, Int.ofNat e.val] ∈ types := by
  decide +kernel

def sums (g t p : Vec) : Nat → Vec
  | 0 => c 2
  | 1 => t
  | n+2 => add (mul g t (sums g t p (n+1))) (scale (-1) (mul g p (sums g t p n)))

def check (r : Case) : Bool :=
  let g := r.g
  let inv : Int := if r.m == 1 then 1 else 7
  let rest (j : Nat) := add (c r.n) (scale r.l (pow g X j))
  let t := scale (-inv) (rest 1)
  let p := scale 7 (add (pow g t 2) (scale inv (rest 2)))
  let power (j : Nat) := add (scale r.m (sums g t p j)) (rest j)
  let t₁ := -r.l * inv
  let p₂ := 7*(t₁^2 + r.l*inv)
  let lead := r.m * (t₁^3 - 3*t₁*p₂) + r.l
  let u := pow g (scale 3 (power 4)) 5
  let v := pow g (scale 5 (power 5)) 4
  r.m*inv%13 == 1 && lead%13 != 0 && power 1 == c 0 && power 2 == c 0 &&
    power 3 == c 0 && r.first != 0 && r.second != 0 &&
    norm g (add (scale 32 v) (scale 625 u)) == r.first && norm g (H g u v) == r.second

theorem inverses : (2*7 : Int)%13 = 1 ∧ (-4*3 : Int)%13 = 1 ∧ (-5*5 : Int)%13 = 1 := by
  decide

set_option maxHeartbeats 3000000 in
theorem transversality_table : casesTable.all check = true := by decide +kernel

end Septic.EllipticSlices
