import Septic.SignExtraction

/-! Записка 48, §§6–7. Суммы векторных коэффициентов на всех парах
и на семи звёздах полного графа. Считаем суммы без деления на размеры слоёв. -/
namespace Septic.SignAverages

def meets (i : Nat) (e : Edge) : Bool := i == e.1 || i == e.2
def common (k : Nat) : ℤ := if k = 1 then 3 else if k = 2 then 1 else -5
def near (k : Nat) : ℤ := if k = 1 then -1 else if k = 2 then -4 else -5
def far (k : Nat) : ℤ := if k = 1 then 1 else if k = 2 then 2 else -1

set_option maxHeartbeats 2000000 in
theorem totals :
    ([1,2,3].all fun k =>
      common k != 0 && near k != far k &&
      (edges.all fun e => total (layer k) e == common k) &&
      (labels.all fun i => edges.all fun e =>
        total (minus k i) e == if meets i e then near k else far k)) = true := by
  decide +kernel

theorem data {k : Nat} (hk : k ∈ [1,2,3]) :
    ((common k ≠ 0 ∧ near k ≠ far k) ∧
      (∀ e ∈ edges, total (layer k) e = common k)) ∧
      (∀ i ∈ labels, ∀ e ∈ edges, total (minus k i) e =
        if meets i e then near k else far k) := by
  have t := List.all_eq_true.mp totals k hk
  simpa only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq] using t

variable {V : Type} [AddCommGroup V]

def incident (B : Edge → V) (i : Nat) : V :=
  (edges.map fun e => if meets i e then B e else 0).sum

theorem weighted (B : Edge → V) (l : List Pattern) (w : Edge → ℤ)
    (hw : ∀ e ∈ edges, total l e = w e) (h : ∀ s ∈ l, evaluate B s = 0) :
    (edges.map fun e => w e • B e).sum = 0 := by
  have hz := combine B l (fun _ => 1) h
  simp only [one_mul] at hz
  have eq : edges.map (fun e => w e • B e) =
      edges.map (fun e => total l e • B e) :=
    List.map_congr_left (fun e he => by simp only [hw e he])
  rw [eq]
  exact hz

theorem split_weight (i : Nat) (e : Edge) (x : V) (a b : ℤ) :
    (if meets i e then a else b) • x =
      (a-b) • (if meets i e then x else 0) + b • x := by
  by_cases hm : meets i e = true <;> simp [hm, sub_smul]

variable [IsAddTorsionFree V]

theorem cancel_weight {a : ℤ} {x : V} (ha : a ≠ 0) (h : a • x = 0) : x = 0 :=
  zsmul_right_injective ha (h.trans (smul_zero a).symm)

theorem all_pairs (B : Edge → V) {k : Nat} (hk : k ∈ [1,2,3])
    (h : ∀ s ∈ layer k, evaluate B s = 0) : (edges.map B).sum = 0 := by
  obtain ⟨⟨⟨hc,_⟩,ht⟩,_⟩ := data hk
  apply cancel_weight hc
  rw [distribute]
  exact weighted B _ (fun _ => common k) ht h

theorem at_label (B : Edge → V) {k : Nat} (hk : k ∈ [1,2,3])
    (h : ∀ s ∈ layer k, evaluate B s = 0) (i : Nat) (hi : i ∈ labels) :
    incident B i = 0 := by
  obtain ⟨⟨⟨_,hd⟩,_⟩,ht⟩ := data hk
  have h' : ∀ s ∈ minus k i, evaluate B s = 0 :=
    fun s hs => h s (List.mem_filter.mp hs).1
  have hz := weighted B (minus k i)
    (fun e => if meets i e then near k else far k) (ht i hi) h'
  simp only [split_weight, List.sum_map_add] at hz
  rw [← distribute, ← distribute, all_pairs B hk h, smul_zero, add_zero] at hz
  exact cancel_weight (sub_ne_zero.mpr hd) hz

end Septic.SignAverages
