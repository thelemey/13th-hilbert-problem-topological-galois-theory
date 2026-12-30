/-! Записка 31, §§5,7. По отдельности учитываем компоненты, собственные
значения и степени дивизоров. Входные данные — (4), размерностные
неравенства для двух вложений и неравенство Скотта. -/
namespace Septic.ScottBounds

def total {α : Type} (f : α → Nat) (s : List α) : Nat := (s.map f).sum

theorem mono {α : Type} {f g : α → Nat} {s : List α}
    (h : ∀ x ∈ s, f x ≤ g x) : total f s ≤ total g s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem pick {α : Type} {f : α → Nat} {s : List α}
    (h : 0 < total f s) : ∃ x ∈ s, 0 < f x := by
  induction s with
  | nil => exact False.elim (Nat.lt_irrefl _ h)
  | cons a t ih =>
    change 0 < f a + total f t at h
    by_cases ha : 0 < f a
    · exact ⟨a,by simp,ha⟩
    obtain ⟨x,hx,hp⟩ := ih (by omega)
    exact ⟨x,by simp [hx],hp⟩

/-- Одна компонента для фиксированного λ порядка e > 1.
rχ — число узлов с нетривиальным локальным характером. -/
structure Entry where
  m : Nat
  g : Nat
  r : Nat
  rχ : Nat
  d : Nat
  copies : Nat

def Entry.valid (e : Nat) (a : Entry) : Prop :=
  0 < a.m ∧ a.rχ ≤ a.r ∧ 4 * a.copies ≤ a.d ∧
  (if e ∣ a.m then a.d = 2*a.g ∨ a.d + 2 = 2*a.g + a.rχ else a.d = 0)

def quota (e : Nat) (a : Entry) : Nat :=
  if e ∣ a.m then a.d / 4 else 0

structure Eigen where
  order : Nat
  dim : Nat
  entries : List Entry

def Eigen.valid (x : Eigen) : Prop :=
  1 < x.order ∧ (∀ a ∈ x.entries, a.valid x.order) ∧
  6*x.dim ≤ total Entry.copies x.entries

def bound (x : Eigen) : Nat := total (quota x.order) x.entries / 6

theorem five {x : Eigen} (h : x.valid) :
    6*x.dim ≤ total Entry.copies x.entries ∧
    total Entry.copies x.entries ≤ total (quota x.order) x.entries := by
  refine ⟨h.2.2,mono ?_⟩
  intro a ha
  obtain ⟨_,_,hd,he⟩ := h.2.1 a ha
  unfold quota
  split <;> rename_i hh
  · omega
  · rw [if_neg hh] at he
    omega

theorem small {x : Eigen} (h : x.valid) : x.dim ≤ bound x := by
  have hh := Nat.le_trans (five h).1 (five h).2
  unfold bound
  omega

theorem threshold {x : Eigen} (h : x.valid) (hp : 0 < x.dim) :
    ∃ a ∈ x.entries, x.order ∣ a.m ∧ 1 < a.m ∧ 4 ≤ a.d ∧
      4 ≤ max (2*a.g) (2*a.g + a.rχ - 2) ∧
      (a.g = 0 → 6 ≤ a.r) ∧ (a.g = 1 → 4 ≤ a.r) := by
  have hh := (five h).1
  obtain ⟨a,ha,hn⟩ := pick (f := Entry.copies) (s := x.entries) (by omega)
  obtain ⟨hm,hr,hd,he⟩ := h.2.1 a ha
  by_cases hv : x.order ∣ a.m
  · rw [if_pos hv] at he
    have hh' := Nat.le_of_dvd hm hv
    have ho := h.1
    exact ⟨a,ha,hv,by omega,by omega,by omega,by omega,by omega⟩
  rw [if_neg hv] at he
  omega

structure Boundary where
  degree : Nat
  spectrum : List Eigen

def Boundary.valid (B : Boundary) : Prop := ∀ x ∈ B.spectrum, x.valid
def rank (B : Boundary) : Nat := B.degree * total Eigen.dim B.spectrum
def cost (B : Boundary) : Nat := B.degree * total bound B.spectrum

/-- (6) с целочисленной правой частью. В rank входят только λ ≠ 1. -/
theorem six {s : List Boundary} {growth moving : Nat}
    (hs : ∀ B ∈ s, B.valid) (hb : growth ≤ moving)
    (scott : 2*moving ≤ total rank s) :
    growth ≤ moving ∧ moving ≤ total cost s / 2 := by
  have hh : total rank s ≤ total cost s := mono fun B hB =>
    Nat.mul_le_mul_left _ (mono fun x hx => small (hs B hB x hx))
  exact ⟨hb,by omega⟩

theorem no_growth {s : List Boundary} {growth moving : Nat}
    (hs : ∀ B ∈ s, B.valid) (hb : growth ≤ moving)
    (scott : 2*moving ≤ total rank s)
    (low : ∀ B ∈ s, ∀ x ∈ B.spectrum, ∀ a ∈ x.entries,
      1 < a.m → a.g = 0 ∧ a.r ≤ 5) : growth = 0 := by
  apply Classical.byContradiction
  intro hp
  obtain ⟨B,hB,hr⟩ := pick (f := rank) (s := s) (by omega)
  unfold rank at hr
  have he : 0 < total Eigen.dim B.spectrum := by
    apply Classical.byContradiction
    intro h
    rw [show total Eigen.dim B.spectrum = 0 by omega, Nat.mul_zero] at hr
    omega
  obtain ⟨x,hx,hd⟩ := pick he
  obtain ⟨a,ha,_,hm,_,_,h6,_⟩ := threshold (hs B hB x hx) hd
  obtain ⟨hg,h5⟩ := low B hB x hx a ha hm
  exact Nat.not_le_of_lt (by decide : 5 < 6) (Nat.le_trans (h6 hg) h5)

end Septic.ScottBounds
