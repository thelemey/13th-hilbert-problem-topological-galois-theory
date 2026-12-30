import Septic.SignLine
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring

/-! Записка 48, §§5–7. Координатная реализация внешнего произведения
совокупностью всех миноров порядка два, в том числе в трёхмерном Q. -/
namespace Septic.SignAverages
variable {F I : Type} [Field F]

def minors (F I : Type) [Field F] : (I → F) →ₗ[F] (I → F) →ₗ[F] I → I → F :=
  LinearMap.mk₂ F (fun x y i j => x i * y j - x j * y i)
    (by intro x y z; funext i j; simp only [Pi.add_apply]; ring)
    (by intro c x y; funext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro x y z; funext i j; simp only [Pi.add_apply]; ring)
    (by intro c x y; funext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem minors_alt (x : I → F) : minors F I x x = 0 := by
  funext i j
  change x i * x j - x j * x i = 0
  rw [mul_comm, sub_self]

theorem minors_detect : Detects (minors F I) := by
  intro v w hv hz
  have hn : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext fun i => Classical.byContradiction fun hh => h ⟨i,hh⟩)
  obtain ⟨i,hi⟩ := hn
  refine ⟨w i / v i, ?_⟩
  funext j
  have ht := congrFun (congrFun hz i) j
  change v i * w j - v j * w i = 0 at ht
  change w j = w i / v i * v j
  rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm, sub_eq_zero.mp ht, mul_comm]

theorem minors_torsion [CharZero F] : IsAddTorsionFree (I → I → F) := by
  constructor
  intro n hn x y h
  funext i j
  have he := congrFun (congrFun h i) j
  simp only [Pi.smul_apply, nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : F) ≠ 0) he

theorem coordinate_conclusion [CharZero F] (q : Nat → I → F)
    (sep : Separate (minors F I) q) (h : Nat → F) (hn : ∀ i ∈ labels, h i ≠ 0)
    (hs : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → h i ^ 2 ≠ h j ^ 2)
    {k : Nat} (hk : k ∈ [1,2,3])
    (hz : ∀ s ∈ layer k, minors F I (labels.map (signed (leftCol h q) s)).sum
      (labels.map (signed (rightCol h q) s)).sum = 0) :
    (labels.map (leftCol h q)).sum = 0 ∧ (labels.map (rightCol h q)).sum = 0 := by
  letI : IsAddTorsionFree (I → I → F) := minors_torsion
  exact coherent_zero _ minors_alt minors_detect q sep h hn hs hk hz

theorem some_sign [CharZero F] (q : Nat → I → F) (h : Nat → F) (e : Edge)
    (he : e ∈ edges) (hne : minors F I (q e.1) (q e.2) ≠ 0)
    (ha : h e.1 ≠ 0) (hb : h e.2 ≠ 0) (hs : h e.1 ^ 2 ≠ h e.2 ^ 2) :
    ∃ s ∈ reps, minors F I (labels.map (signed (leftCol h q) s)).sum
      (labels.map (signed (rightCol h q) s)).sum ≠ 0 := by
  letI : IsAddTorsionFree (I → I → F) := minors_torsion
  by_contra hz
  have ht := extract_terms (minors F I) minors_alt h q
    (fun s hs => Classical.byContradiction fun hh => hz ⟨s,hs,hh⟩) e he
  have eq := sub_eq_zero.mp ((smul_eq_zero_iff_left hne).mp ht)
  apply hs
  rw [pow_two, pow_two]
  exact (div_eq_div_iff hb ha).mp eq

end Septic.SignAverages
