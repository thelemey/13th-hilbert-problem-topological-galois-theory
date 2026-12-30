import Septic.SignAverages
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Module.Basic

/-! Записка 48, §5. Извлечение коэффициентов из (5) над произвольной
абелевой группой без кручения, в том числе над внешним квадратом
векторного пространства в характеристике нуль. -/
namespace Septic.SignAverages

variable {V : Type} [AddCommGroup V]

def evaluate (B : Edge → V) (s : Pattern) : V :=
  (edges.map fun e => value e s • B e).sum

theorem distribute {α : Type} (l : List α) (f : α → V) (a : ℤ) :
    a • (l.map f).sum = (l.map fun i => a • f i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

theorem collect {α : Type} (l : List α) (f : α → ℤ) (x : V) :
    (l.map f).sum • x = (l.map fun i => f i • x).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, add_smul, ih]

theorem transpose_sum {α β : Type} (l : List α) (r : List β) (f : α → β → V) :
    (l.map fun i => (r.map (f i)).sum).sum =
      (r.map fun j => (l.map fun i => f i j).sum).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem vanishing {α : Type} (l : List α) (f : α → V)
    (h : ∀ i ∈ l, f i = 0) : (l.map f).sum = 0 := by
  have he : l.map f = l.map (fun _ => (0 : V)) := List.map_congr_left h
  rw [he]
  simp

/-- Линейная комбинация равенств на произвольном наборе знаков. -/
theorem combine (B : Edge → V) (l : List Pattern) (w : Pattern → ℤ)
    (h : ∀ s ∈ l, evaluate B s = 0) :
    (edges.map fun e => (l.map fun s => w s * value e s).sum • B e).sum = 0 := by
  have hz := vanishing l (fun s => w s • evaluate B s)
    (fun s hs => by simp only [h s hs, smul_zero])
  simp only [evaluate, distribute, ← mul_smul] at hz
  rw [transpose_sum] at hz
  simp only [collect]
  exact hz

theorem single (B : Edge → V) (a : Edge) (l : List Edge)
    (hd : l.Nodup) (ha : a ∈ l) :
    (l.map fun e => (if a == e then (64 : ℤ) else 0) • B e).sum = (64 : ℤ) • B a := by
  induction l with
  | nil => simp at ha
  | cons i l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons]
    by_cases hai : a = i
    · subst i
      have hz := vanishing l (fun e => (if a == e then (64 : ℤ) else 0) • B e)
        (fun e he => by simp [show a ≠ e from fun h => hn (h.symm ▸ he)])
      rw [hz]
      simp
    · have ha' := (List.mem_cons.mp ha).resolve_left hai
      simp only [ih ht ha']
      simp [hai]

theorem pairing (B : Edge → V) (a : Edge) (ha : a ∈ edges) :
    (reps.map fun s => value a s • evaluate B s).sum = (64 : ℤ) • B a := by
  have hd : edges.Nodup := by decide +kernel
  have he : ∀ e ∈ edges, gram a e = if a == e then 64 else 0 := by
    intro e h
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp orthogonal a ha) e h)
  simp only [evaluate, distribute, ← mul_smul]
  rw [transpose_sum, ← single B a edges hd ha]
  congr 1
  apply List.map_congr_left
  intro e h
  rw [← he e h, gram, collect]

theorem extract [IsAddTorsionFree V] (B : Edge → V)
    (h : ∀ s ∈ reps, evaluate B s = 0) (a : Edge) (ha : a ∈ edges) : B a = 0 := by
  apply zsmul_right_injective (show (64 : ℤ) ≠ 0 by decide)
  change (64 : ℤ) • B a = (64 : ℤ) • (0 : V)
  rw [← pairing B a ha, smul_zero]
  exact vanishing _ _ (fun s hs => by simp only [h s hs, smul_zero])

end Septic.SignAverages
