import Septic.AlgebraicTransport
import Septic.TowerCriterion
import Septic.FieldDegrees
import Septic.TwoParameters

/-! Записка 57. §§1–2. Башни с заданным числом аргументов на каждом шаге. -/
namespace Septic.Torus
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {A B D E F K L : IntermediateField k Ω} {n m d : ℕ} {u v : List ℕ}

def Move (E F : IntermediateField k Ω) (n : ℕ) : Prop :=
  ∃ D : IntermediateField k Ω, D ≤ E ∧ Algebra.trdeg k D ≤ n ∧
    ∃ x : Ω, IsAlgebraic D x ∧ F = E ⊔ k⟮x⟯

theorem Move.le (h : Move E F n) : E ≤ F := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact le_sup_left

theorem Move.mono (h : Move E F n) (hn : n ≤ m) : Move E F m := by
  obtain ⟨D,hd,ht,x,hx,rfl⟩ := h
  exact ⟨D,hd,ht.trans (by exact_mod_cast hn),x,hx,rfl⟩

theorem Move.rebase (h : Move E F n) (B : IntermediateField k Ω) :
    Move (B ⊔ E) (B ⊔ F) n := by
  obtain ⟨D,hd,ht,x,hx,rfl⟩ := h
  exact ⟨D,hd.trans le_sup_right,ht,x,hx,(sup_assoc _ _ _).symm⟩

theorem Move.degree (h : Move E F n) : 0 < extensionDegree E F := by
  obtain ⟨D,hd,_,x,hx,rfl⟩ := h
  have he : IsAlgebraic E x := transport_algebraic (RingHom.id Ω)
    (fun z : D => algebraic_mem_of (hd z.property)) hx
  letI := adjoin.finiteDimensional he.isIntegral
  rw [← restrictScalars_adjoin_eq_sup,degree_restrict]
  exact Module.finrank_pos

theorem move_two : Move E F 2 ↔ Septic.Step E F := by
  have he (D : IntermediateField k Ω) : Algebra.trdeg k D ≤ (↑(2:ℕ) : Cardinal) ↔
      Algebra.trdeg k D < 3 := by
    rw [← Order.lt_succ_iff, Cardinal.succ_natCast]
    norm_num
  simp only [Move,Septic.Step,he]

inductive Route : IntermediateField k Ω → IntermediateField k Ω → List ℕ → Prop
  | nil (E) : Route E E []
  | cons {E F B n u} : Move E F n → Route F B u → Route E B (n::u)

theorem Route.le (h : Route E F u) : E ≤ F := by
  induction h with
  | nil => exact le_rfl
  | cons a _ ih => exact a.le.trans ih

theorem Route.trans (h : Route E F u) (h' : Route F B v) : Route E B (u ++ v) := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact .cons a (ih h')

theorem Route.rebase (h : Route E F u) (B : IntermediateField k Ω) :
    Route (B ⊔ E) (B ⊔ F) u := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (a.rebase B) ih

theorem Route.degree (h : Route E F u) : 0 < extensionDegree E F := by
  induction h with
  | nil E =>
    have hb : adjoin E (E : Set Ω) = ⊥ := eq_bot_iff.mpr (adjoin_le_iff.mpr fun x hx =>
      (⊥ : IntermediateField E Ω).algebraMap_mem (⟨x,hx⟩ : E))
    rw [extensionDegree,hb,IntermediateField.finrank_bot]
    decide
  | cons a b ih =>
    rw [← degree_mul a.le b.le]
    exact Nat.mul_pos a.degree ih

def Bounded (E F : IntermediateField k Ω) (d : ℕ) : Prop :=
  ∃ u : List ℕ, (∀ n ∈ u, n ≤ d) ∧ Route E F u

theorem bounded_two : Bounded E F 2 ↔ Tower E F := by
  constructor
  · rintro ⟨u,hu,h⟩
    induction h with
    | nil => exact .refl
    | cons a _ ih =>
      exact (Tower.snoc .refl (move_two.mp (a.mono (hu _ (List.mem_cons_self ..))))).trans
        (ih fun i hi => hu i (List.mem_cons_of_mem _ hi))
  intro h
  induction h with
  | refl => exact ⟨[],by simp,.nil _⟩
  | snoc _ a ih =>
    obtain ⟨u,hu,hr⟩ := ih
    refine ⟨u ++ [2],?_,hr.trans (.cons (move_two.mpr a) (.nil _))⟩
    intro n hn
    rcases List.mem_append.mp hn with hi|hi
    · exact hu n hi
    exact (List.mem_singleton.mp hi).le

end Septic.Torus
