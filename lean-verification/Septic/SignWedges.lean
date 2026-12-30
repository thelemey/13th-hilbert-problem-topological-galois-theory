import Septic.SignIncident
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

/-! Записка 48, §5. Раскрытие (5) для произвольного знакопеременного
билинейного отображения D. Скалярные множители при qᵢ и qⱼ отделяются
после группировки смешанных членов. -/
namespace Septic.SignAverages

def pairs : List Nat → List Edge
  | [] => []
  | i :: l => l.map (fun j => (i,j)) ++ pairs l

theorem ordered : pairs labels = edges := by decide +kernel

variable {F V U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] (D : V →ₗ[F] V →ₗ[F] U)

def cross (p r : Nat → V) (e : Edge) : U :=
  D (p e.1) (r e.2) + D (p e.2) (r e.1)

theorem heads (p r : Nat → V) (i : Nat) (l : List Nat) :
    (l.map fun j => cross D p r (i,j)).sum =
      D (p i) (l.map r).sum + D (l.map p).sum (r i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [cross, List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    abel

theorem expand (p r : Nat → V) (hd : ∀ i, D (p i) (r i) = 0) (l : List Nat) :
    D (l.map p).sum (l.map r).sum = ((pairs l).map (cross D p r)).sum := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    simp only [pairs, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, heads, map_add, LinearMap.add_apply, hd, ih]
    abel

theorem unsigned (p r : Nat → V) (hd : ∀ i, D (p i) (r i) = 0) :
    D (labels.map p).sum (labels.map r).sum = (edges.map (cross D p r)).sum := by
  rw [expand D p r hd, ordered]

def signed (p : Nat → V) (s : Pattern) (i : Nat) := eps s i • p i

theorem factors (a b : ℤ) (x y : V) :
    D (a • x) (b • y) = (a*b) • D x y := by
  rw [map_zsmul, ← LinearMap.flip_apply, map_zsmul, LinearMap.flip_apply,
    mul_comm, mul_smul]

theorem signed_sum (p r : Nat → V) (hd : ∀ i, D (p i) (r i) = 0) (s : Pattern) :
    D (labels.map (signed p s)).sum (labels.map (signed r s)).sum =
      evaluate (cross D p r) s := by
  rw [unsigned D _ _ (by intro i; simp only [signed, factors, hd, smul_zero])]
  unfold evaluate
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [signed, cross, value, factors, smul_add, mul_comm (eps s e.2) (eps s e.1)]

def leftCol (h : Nat → F) (q : Nat → V) (i : Nat) := h i • q i
def rightCol (h : Nat → F) (q : Nat → V) (i : Nat) := (h i)⁻¹ • q i

theorem diag (alt : ∀ x, D x x = 0) (h : Nat → F) (q : Nat → V) (i : Nat) :
    D (leftCol h q i) (rightCol h q i) = 0 := by
  simp only [leftCol, rightCol, map_smul, LinearMap.smul_apply, alt, smul_zero]

theorem reverse_pair (alt : ∀ x, D x x = 0) (x y : V) : D y x = - D x y := by
  have hh := alt (x+y)
  simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at hh
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hh)

def term (h : Nat → F) (q : Nat → V) (e : Edge) : U :=
  (h e.1 / h e.2 - h e.2 / h e.1) • D (q e.1) (q e.2)

theorem coefficient (alt : ∀ x, D x x = 0) (h : Nat → F) (q : Nat → V) :
    cross D (leftCol h q) (rightCol h q) = term D h q := by
  funext e
  simp only [cross, leftCol, rightCol, map_smul, LinearMap.smul_apply,
    term, div_eq_mul_inv, sub_smul, ← mul_smul]
  rw [reverse_pair D alt (q e.1) (q e.2), smul_neg, sub_eq_add_neg,
    mul_comm (h e.2)⁻¹ (h e.1), mul_comm (h e.1)⁻¹ (h e.2)]

theorem formula_five (alt : ∀ x, D x x = 0) (h : Nat → F) (q : Nat → V) (s : Pattern) :
    D (labels.map (signed (leftCol h q) s)).sum
      (labels.map (signed (rightCol h q) s)).sum = evaluate (term D h q) s := by
  rw [signed_sum D _ _ (diag D alt h q), coefficient D alt]

theorem extract_terms [IsAddTorsionFree U] (alt : ∀ x, D x x = 0)
    (h : Nat → F) (q : Nat → V)
    (hz : ∀ s ∈ reps, D (labels.map (signed (leftCol h q) s)).sum
      (labels.map (signed (rightCol h q) s)).sum = 0) (e : Edge) (he : e ∈ edges) :
    term D h q e = 0 := by
  apply extract _ _ e he
  intro s hs
  rw [← formula_five D alt]
  exact hz s hs

end Septic.SignAverages
