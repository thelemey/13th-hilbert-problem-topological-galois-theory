import Septic.WildScan
import Septic.HassePermuting
import Septic.FieldDegrees

/-! Записка 56. §5. Одно конечное расширение поля одного аргумента для конечного семейства мест. -/
namespace Septic.Wild
open Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω]

namespace Scan

noncomputable def poly (s : Scan K) (a : Ω) : Polynomial K⟮a⟯ :=
  let t := parameter K a
  septic t (s.B.lift (algebraMap K K⟮a⟯) t) (s.C.lift (algebraMap K K⟮a⟯) t)

theorem eval_over [Algebra M Ω] (a b c : M) (y : Ω) :
    aeval y (septic a b c) =
      f (algebraMap M Ω a) (algebraMap M Ω b) (algebraMap M Ω c) y := by
  simp [septic,f]

theorem mem_poly (s : Scan K) (a y : Ω) :
    y ∈ (s.poly a).rootSet Ω ↔
      f a (s.B.lift (algebraMap K Ω) a) (s.C.lift (algebraMap K Ω) a) y = 0 := by
  have hn : s.poly a ≠ 0 := (monic_septic _ _ _).ne_zero
  rw [mem_rootSet_of_ne hn]
  unfold poly
  dsimp only
  rw [eval_over,Ratio.lift_map,Ratio.lift_map]
  rfl

variable {ι : Type} [Finite ι] (s : ι → Scan K) (a : Ω)

noncomputable def allRoots (s : ι → Scan K) (a : Ω) : Set Ω :=
  ⋃ i, ((s i).poly a).rootSet Ω

theorem finite_roots : (allRoots s a).Finite :=
  Set.finite_iUnion fun i => rootSet_finite ((s i).poly a) Ω

omit [Finite ι] in
theorem algebraic_root {z : Ω} (h : z ∈ allRoots s a) : IsAlgebraic K⟮a⟯ z := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  exact isAlgebraic_of_mem_rootSet hi

theorem finite_field {B : IntermediateField K Ω} (ha : a ∈ B) :
    FiniteDimensional B (adjoin B (allRoots s a)) := by
  letI : Finite (allRoots s a) := (finite_roots s a).to_subtype
  have hl : K⟮a⟯ ≤ B := adjoin_simple_le_iff.mpr ha
  exact finiteDimensional_adjoin fun z hz =>
    (transport_algebraic (F:=B) (RingHom.id Ω) (fun u => algebraic_mem_of (hl u.property))
      (algebraic_root s a hz)).isIntegral

noncomputable abbrev field (s : ι → Scan K) (a : Ω) := adjoin K⟮a⟯ (allRoots s a)

theorem field_finite : FiniteDimensional K⟮a⟯ (field s a) :=
  finite_field s a (mem_adjoin_simple_self K a)

theorem field_le (b : Ω) : (field s a).restrictScalars K ≤ pairBase K a b := by
  intro z hz
  have hl : K⟮a⟯ ≤ K⟮a,b⟯ := adjoin_simple_le_iff.mpr (mem_adjoin_pair_left K a b)
  letI := field_finite s a
  have ht : IsAlgebraic K⟮a⟯ z := (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : field s a)).algHom
    (field s a).val
  exact pair_algebraic.mpr (transport_algebraic (F:=K⟮a,b⟯) (RingHom.id Ω)
    (fun u => algebraic_mem_of (hl u.property)) ht)

omit [Finite ι] in
theorem all_split (E : IntermediateField K Ω) (h : (field s a).restrictScalars K ≤ E)
    (i : ι) : (s i).SplitsIn a E := by
  intro y hy
  exact h (subset_adjoin K⟮a⟯ _ (Set.mem_iUnion.mpr ⟨i,((s i).mem_poly a y).mpr hy⟩))

theorem finite_join {B : IntermediateField K Ω} (ha : a ∈ B) :
    0 < extensionDegree B (B ⊔ (field s a).restrictScalars K) := by
  have hl : K⟮a⟯ ≤ B := adjoin_simple_le_iff.mpr ha
  letI := finite_field s a ha
  rw [field,restrictScalars_adjoin_eq_sup,← sup_assoc,sup_eq_left.mpr hl,
    ← restrictScalars_adjoin_eq_sup,degree_restrict]
  exact Module.finrank_pos

end Scan

end Septic.Wild
