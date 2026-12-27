import Septic.ConstantTower

/-! Устойчивость малого шага при переходе к промежуточному полю.
Если T порождено над E элементами, алгебраическими над B, то у
любого промежуточного поля есть один такой образующий. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField

variable {B E T : Type} [Field B] [Field E] [Field T]
    [Algebra B E] [Algebra B T] [Algebra E T] [IsScalarTower B E T]

def GeneratedOver (B E T : Type) [Field B] [Field E] [Field T]
    [Algebra B T] [Algebra E T] : Prop :=
  adjoin E (algebraicClosure B T : Set T) = ⊤

theorem primitive_generated [CharZero B] [FiniteDimensional E T]
    (hc : algebraicClosure B E = ⊥) (h : GeneratedOver B E T) :
    ∃ z : T, IsAlgebraic B z ∧ E⟮z⟯ = ⊤ := by
  let Q := algebraicClosure B T
  letI : FiniteDimensional B Q := (regular_degree_dvd hc Q.val).1
  obtain ⟨z,hz⟩ := Field.exists_primitive_element B Q
  refine ⟨z,mem_algebraicClosure_iff.mp z.property,?_⟩
  apply eq_top_iff.mpr
  rw [← show adjoin E (Q : Set T) = ⊤ from h,adjoin_le_iff]
  let S := (E⟮(z : T)⟯).restrictScalars B
  have hl : B⟮z⟯ ≤ S.comap Q.val := adjoin_simple_le_iff.mpr
    (show (z : T) ∈ E⟮(z : T)⟯ from mem_adjoin_simple_self E _)
  rw [hz] at hl
  exact fun y hy => hl (show (⟨y,hy⟩ : Q) ∈ (⊤ : IntermediateField B Q) from trivial)

theorem intermediate_generated (R : IntermediateField E T) {z : T}
    (hz : IsAlgebraic B z) (ht : E⟮z⟯ = ⊤) : GeneratedOver B E R := by
  let A := adjoin E (algebraicClosure B R : Set R)
  have he : A⟮z⟯ = ⊤ := by
    have hl : E⟮z⟯ ≤ (A⟮z⟯).restrictScalars E :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self A z)
    rw [ht] at hl
    exact eq_top_iff.mpr (fun x _ => hl (show x ∈ (⊤ : IntermediateField E T) from trivial))
  apply eq_top_iff.mpr
  intro x _
  by_contra hn
  have hx : x ∉ (⊥ : IntermediateField A R) := by
    rintro h
    obtain ⟨a,rfl⟩ := mem_bot.mp h
    exact hn a.property
  letI : IsScalarTower B R T := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply B E R,← IsScalarTower.algebraMap_apply E R T,
      IsScalarTower.algebraMap_apply B E T]
  letI : IsScalarTower B A R := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply B E A,← IsScalarTower.algebraMap_apply E A R,
      IsScalarTower.algebraMap_apply B E R]
  letI : IsScalarTower B A T := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply B R T,IsScalarTower.algebraMap_apply B A R,
      IsScalarTower.algebraMap_apply A R T]
  obtain ⟨y,hy,ha⟩ := descend_step B hz hx
    (show algebraMap R T x ∈ A⟮z⟯ by rw [he]; trivial)
  exact hy (mem_bot.mpr ⟨⟨y,subset_adjoin E (algebraicClosure B R : Set R)
    (mem_algebraicClosure_iff.mpr ha)⟩,rfl⟩)

theorem intermediate_primitive [CharZero B] [FiniteDimensional E T]
    (hc : algebraicClosure B E = ⊥) (h : GeneratedOver B E T) (R : IntermediateField E T) :
    ∃ z : R, IsAlgebraic B z ∧ E⟮z⟯ = ⊤ := by
  obtain ⟨z,hz,ht⟩ := primitive_generated hc h
  exact primitive_generated hc (intermediate_generated R hz ht)

end Septic
