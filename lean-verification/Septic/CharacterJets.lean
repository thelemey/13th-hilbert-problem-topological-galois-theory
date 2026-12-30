import Septic.DegreeSeparator

/-! Записка 20, §§3,5–7. Локальная оценка из записки 21
используется здесь только через формулу для ℓ. -/
namespace Septic.CharacterJets

def pairs : List (Nat × Nat) := [(6,1),(6,2),(5,1)]
def ks := List.range 7

def jet (n j k : Nat) : Nat := (3*k*n+42*j)/(7*n)-2
def twist (n j k : Nat) : Nat := 6+k+30*j/n

theorem jet_table :
    (pairs.map fun p => ks.map (jet p.1 p.2)) =
      [[0,0,0,0,0,1,1],[0,0,0,1,1,2,2],[0,0,0,0,0,1,1]] ∧
    (pairs.all fun p => 30*p.2%p.1 == 0 &&
      ks.all fun k => let l := jet p.1 p.2 k
                      let m := twist p.1 p.2 k
                      l ≤ 2 && (l == 0 || 10 ≤ m) && (l ≤ 1 || 21 ≤ m)) = true ∧
    twist 6 2 5 = 21 ∧ twist 6 2 6 = 22 := by decide +kernel

open DegreeSeparator
/-- Места фиксируются в порядке λ₁,…,λ₄, затем три нуля. -/
def word : List Nat := [1,2,3,4,0,0,0]

theorem interpolation (t : List Nat) (ht : word.Perm t) :
    (survives word t ↔ word = t) ∧ degrees word = [4,3,2,1,0,0,0] ∧
    (degrees word).sum = 10 ∧ 2*(degrees word).sum+1 = 21 ∧ 7*6*5*4 = 840 := by
  refine ⟨separate _ _ ht, ?_⟩
  decide +kernel

/-- Обращение ненулевого веса после комплексного сопряжения. -/
theorem conjugate (n j : Nat) (hn : n = 5 ∨ n = 6)
    (hj : 0 < j) (hlt : j < n) :
    ((n,j) ∉ pairs ↔ 1 ≤ n-j ∧ n-j ≤ 3) ∧ 2*(3-1) < n := by
  simp [pairs]
  omega

theorem wedge (j : Nat) (hr : 1 ≤ j ∧ j ≤ 3) (hw : 1 ≤ (j+j)%6 ∧ (j+j)%6 ≤ 3) :
    j = 1 := by omega

theorem window (n j : Nat) (hj : j < n) (h : n/2 < j) :
    n-j ≤ n-1-n/2 ∧ 2*(n-1-n/2) < n := by omega

theorem window_no_zero (n j : Nat) (hj : j < n) (h : n/2-1 < j) :
    1 ≤ n-j ∧ n-j ≤ n-n/2 ∧ 2*(n-n/2-1) < n := by omega

end Septic.CharacterJets
