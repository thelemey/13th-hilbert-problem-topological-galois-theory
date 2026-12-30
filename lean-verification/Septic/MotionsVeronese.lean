import Septic.MotionsInvariantForms

/-! Записка 61. §6. Порождение подкольца Веронезе инвариантов одной однородной компонентой. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}

def ReducesAbove (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n)
    (S : Finset (MvPolynomial (Fin n) k)) (t : ℕ) : Prop :=
  ∀ a ≥ t, ∀ P : MvPolynomial (Fin n) k, OrbitFixed G i P →
    P.IsHomogeneous (a + Fintype.card G) →
    ∃ c : S → MvPolynomial (Fin n) k, (∀ p, OrbitFixed G i (c p) ∧ (c p).IsHomogeneous a) ∧
      P = ∑ p : S, c p * p.val

theorem ReducesAbove.block [Infinite k] (hr : ReducesAbove G i S t)
    (h : OrbitCoordinates G i S) (ht : t ≤ a) (U : Subalgebra k (MvPolynomial (Fin n) k))
    (ha : invForms k G i a ⊆ U) (hd : invForms k G i D ⊆ U)
    (he : b + Fintype.card G * e = D)
    (hf : OrbitFixed G i P) (hp : P.IsHomogeneous (a + Fintype.card G * e))
    (hg : OrbitFixed G i Q) (hq : Q.IsHomogeneous b) : P*Q ∈ U := by
  induction e generalizing b P Q with
  | zero =>
    simp only [Nat.mul_zero,add_zero] at he hp
    subst b
    exact U.mul_mem (ha ⟨hf,hp⟩) (hd ⟨hg,hq⟩)
  | succ e ih =>
    rw [Nat.mul_succ,← add_assoc] at hp
    obtain ⟨c,hc,rfl⟩ := hr _ (le_trans ht (Nat.le_add_right _ _)) P hf hp
    rw [sum_mul]
    apply U.sum_mem
    intro p _
    rw [mul_assoc]
    exact ih (by rw [Nat.mul_succ] at he; omega) (hc p).1 (hc p).2 ((h.fixed p).mul hg)
      ((h.homogeneous p.property).mul hq)

theorem ReducesAbove.generate [Infinite k] (hr : ReducesAbove G i S t)
    (h : OrbitCoordinates G i S) (he : Fintype.card G * e = D)
    (ht : t ≤ D) (hs : FullSystem G i D T) (hf : OrbitFixed G i P)
    (hp : P.IsHomogeneous (D*r)) : P ∈ Algebra.adjoin k (↑T : Set _) := by
  let U := Algebra.adjoin k (↑T : Set (MvPolynomial (Fin n) k))
  have hd : invForms k G i D ⊆ U := fun _ hP => hs.mem hP.1 hP.2
  induction r generalizing P with
  | zero =>
    rw [Nat.mul_zero] at hp
    have hc := homogeneousComponent_of_mem (m:=0) hp
    rw [if_pos rfl,homogeneousComponent_zero] at hc
    rw [← hc]
    exact U.algebraMap_mem _
  | succ r ih =>
    cases r with
    | zero => rw [Nat.mul_one] at hp; exact hd ⟨hf,hp⟩
    | succ r =>
      have ha : invForms k G i (D*(r+1)) ⊆ U := fun _ hQ => ih hQ.1 hQ.2
      have hb : t ≤ D*(r+1) := by rw [Nat.mul_succ]; omega
      rw [Nat.mul_succ] at hp
      have hm := hr.block h hb U ha hd (by rw [zero_add,he] : 0 + Fintype.card G * e = D)
        hf (by rwa [he]) (fixed_one k G i) (isHomogeneous_one _ _)
      rwa [mul_one] at hm

def GeneratesVeronese (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (D : ℕ)
    (T : Finset (MvPolynomial (Fin n) k)) : Prop :=
  ∀ r : ℕ, ∀ P : MvPolynomial (Fin n) k, OrbitFixed G i P → P.IsHomogeneous (D*r) →
    P ∈ Algebra.adjoin k (↑T : Set _)

theorem OrbitCoordinates.veronese [CharZero k] [IsAlgClosed k]
    (h : OrbitCoordinates G i S) :
    ∃ e : ℕ, 0 < e ∧ ∃ T : Finset (MvPolynomial (Fin n) k),
      FullSystem G i (Fintype.card G * e) T ∧ GeneratesVeronese G i (Fintype.card G * e) T := by
  obtain ⟨t,ht⟩ := h.threshold
  obtain ⟨T,hT⟩ := full_system k G i (Fintype.card G * (t+1))
  have he : t ≤ Fintype.card G * (t+1) :=
    (Nat.le_succ t).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  exact ⟨t+1,Nat.succ_pos _,T,hT,fun _ _ => (show ReducesAbove G i S t from ht).generate
    h rfl he hT⟩

end Septic.Motions
