import Septic.MonodromyDescent

/-! Записка 53. §10. Предварительное расширение поля параметров и регулярность над полем констант. -/
namespace Septic.Monodromy
open IntermediateField Module
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {M P A B : IntermediateField k X} {ρ : A7 →* (X ≃ₐ[k] X)}

noncomputable abbrev relativeBase (M A : IntermediateField k X) := M ⊓ hull A

theorem hull_mono (h : A ≤ B) : hull A ≤ hull B := by
  intro x hx
  exact hull_map (AlgEquiv.refl : X ≃ₐ[k] X) (fun _ hy => h hy) hx

theorem hull_idem (A : IntermediateField k X) : hull (hull A) = hull A := by
  refine le_antisymm ?_ (le_hull _)
  intro x hx
  change x ∈ algebraicClosure (algebraicClosure A X) X at hx
  rw [algebraicClosure.algebraicClosure_eq_bot] at hx
  obtain ⟨a,rfl⟩ := mem_bot.mp hx
  exact a.property

theorem same_hull (h : A ≤ B) (hb : B ≤ hull A) : hull B = hull A :=
  le_antisymm ((hull_mono hb).trans (hull_idem A).le) (hull_mono h)

theorem same_dimension (h : A ≤ B) (hb : B ≤ hull A) :
    Algebra.trdeg k B = Algebra.trdeg k A := by
  have hh (P : IntermediateField k X) : Algebra.trdeg k (hull P) = Algebra.trdeg k P :=
    Curve.closure_dimension k (C:=P) (E:=X)
  rw [← hh B,same_hull h hb,hh]

theorem base_regular (h : A ≤ M) :
    relativeBase M (relativeBase M A) = relativeBase M A := by
  have ha : A ≤ relativeBase M A := le_inf h (le_hull A)
  exact congrArg (fun B => M ⊓ B) (same_hull ha inf_le_right)

theorem replace_base (h : A ≤ M) (E : IntermediateField k X) (ha : A ≤ E) (he : E ≤ M)
    (B : IntermediateField k X) :
    let A' := relativeBase E A
    A ≤ A' ∧ A' ≤ E ∧ relativeBase E A' = A' ∧
    relativeBase M A' = relativeBase M A ∧ relativeBase M (relativeBase M A) = relativeBase M A ∧
    Algebra.trdeg k A' = Algebra.trdeg k A ∧
    Algebra.trdeg k (relativeBase M A) = Algebra.trdeg k A ∧
    E ⊔ (A' ⊔ B) = E ⊔ B ∧ M ⊔ (A' ⊔ B) = M ⊔ B := by
  intro A'
  have hu : A ≤ A' := le_inf ha (le_hull A)
  have he' : A' ≤ E := inf_le_left
  exact ⟨hu,he',base_regular ha,congrArg (fun C => M ⊓ C) (same_hull hu inf_le_right),
    base_regular h,same_dimension hu inf_le_right,same_dimension (le_inf h (le_hull A)) inf_le_right,
    by rw [← sup_assoc,sup_eq_left.mpr he'],by rw [← sup_assoc,sup_eq_left.mpr (he'.trans he)]⟩

end Septic.Monodromy
