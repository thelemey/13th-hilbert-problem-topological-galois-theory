import Septic.HasseCodes

/-! Записка 55. §5. Проверка матрицы по прямоугольникам с фиксированными двумя подмножествами. Внутри прямоугольника меняются только показатели. -/
namespace Septic.HasseWitt
variable {n : ℕ} {four : Bool} {data offset sets lookup : ℕ} {H : ℕ → ℕ}

def start (offset j : ℕ) := digit 8 offset j
def len (offset j : ℕ) := start offset (j+1) - start offset j
def subCode (sets j : ℕ) := digit 12 sets j

def validIndex (data offset sets lookup i : ℕ) :=
  let j := digit 4 lookup i
  let r := i - start offset j
  decide (j < 15 ∧ start offset j + r = i ∧ r < len offset j ∧
    level (codeAt data i) = r+1 ∧ level (codeAt data i) ≤ 17 ∧
    subsetCode (codeAt data i) = subCode sets j)

def indices (data offset sets lookup n : ℕ) := check (validIndex data offset sets lookup) n

theorem index_read (h : indices data offset sets lookup n = true) (i : Fin n) :
    ∃ j r, j < 15 ∧ start offset j + r = i.val ∧ r < len offset j ∧
      level (codeAt data i.val) = r+1 ∧ level (codeAt data i.val) ≤ 17 ∧
      subsetCode (codeAt data i.val) = subCode sets j :=
  ⟨digit 4 lookup i.val,i.val - start offset (digit 4 lookup i.val),
    of_decide_eq_true ((check_iff _ _).mp h _ i.isLt)⟩

def checkRect (offset : ℕ) (H : ℕ → ℕ) (j i p : ℕ) :=
  check (fun r => check (fun s =>
    digit 5 (H (start offset j + r)) (start offset i + s) ==
      digit 512 p (17*(s+1)-(r+1)) % 17) (len offset i)) (len offset j)

def checkStrip (four : Bool) (offset sets : ℕ) (H : ℕ → ℕ) (j : ℕ) :=
  check (fun i =>
    decide (minor four (1:ℕ) (subCode sets j) (subCode sets i) < 2^512) &&
    checkRect offset H j i (minor four (2^512:ℕ) (subCode sets j) (subCode sets i))) 15

def strips (four : Bool) (offset sets : ℕ) (H : ℕ → ℕ) :=
  check (checkStrip four offset sets H) 15

theorem read_entry (h : indices data offset sets lookup n = true)
    (hs : strips four offset sets H = true) (i j : Fin n) :
    safe four (codeAt data i.val) (codeAt data j.val) = true ∧
    digit 5 (H i.val) j.val = number four (codeAt data i.val) (codeAt data j.val) := by
  obtain ⟨a,r,ha,hi,hr,hi',hl,hu⟩ := index_read h i
  obtain ⟨b,s,hb,hj,hs',hj',_,hv⟩ := index_read h j
  have ht := (check_iff _ _).mp ((check_iff _ _).mp hs _ ha) _ hb
  rw [Bool.and_eq_true] at ht
  obtain ⟨hc,he⟩ := ht
  have hh := (check_iff _ _).mp ((check_iff _ _).mp he _ hr) _ hs'
  refine ⟨?_,?_⟩
  · rw [safe,hu,hv];exact hc
  rw [number,if_pos (by omega),minorCoeff,exponent,hu,hv,hi',hj']
  rw [← hi,← hj]
  exact eq_of_beq hh

theorem strips_safe (h : indices data offset sets lookup n = true)
    (hs : strips four offset sets H = true) : noCarry four data n = true := by
  unfold noCarry
  apply (check_iff _ _).mpr
  intro i hi
  exact (check_iff _ _).mpr fun j hj => (read_entry h hs ⟨i,hi⟩ ⟨j,hj⟩).1

end Septic.HasseWitt
