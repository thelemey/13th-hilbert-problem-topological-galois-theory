import Septic.CriticalLimit

/-! Записка 44, §9. Любая независимая подсемья нормированных
координат остаётся независимой при общих критических точках. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] [CharZero Ω]
    {A : IntermediateField F Ω} {x : Label → Ω} {p q : Ω}

theorem critical_independence (hm : ∀ i, x i ∈ A)
    (hp : Transcendental A p) (hq : Transcendental A⟮p⟯ q)
    {v : ι → Label} (hi : AlgebraicIndependent F (normalized x ∘ v)) :
    AlgebraicIndependent F (normalized (criticalImage p q x) ∘ v) := by
  let L := A⟮p⟯
  have ha {a : Ω} (h : a ∈ A) : a ∈ L := L.algebraMap_mem (⟨a,h⟩ : A)
  have ht : p ∈ L := mem_adjoin_simple_self A p
  have hz : Transcendental L (q-p) := by
    intro he
    exact hq (by simpa using he.add (algebraic_mem_of ht))
  obtain ⟨V,j,hj,hz'⟩ := parameter_place hz
  letI : CharZero (Resid V) := residue_charZero j
  have hu (i : Label) : Reduces V (moving p q (x i)) 1 := by
    let a : L := ⟨x i-p,sub_mem (ha (hm i)) ht⟩
    have hn : a ≠ 0 := fun h => distinct_from_pole hp (hm i) (congrArg Subtype.val h)
    exact moving_limit_one (hj a) ((map_ne_zero_iff j j.injective).mpr hn) hz'
  have he (i : ι) : (normalized x ∘ v) i ∈ L := by
    apply ha
    unfold Function.comp normalized cross
    exact div_mem (mul_mem (sub_mem (hm _) (hm _)) (sub_mem (hm _) (hm _)))
      (mul_mem (sub_mem (hm _) (hm _)) (sub_mem (hm _) (hm _)))
  refine independent_of_specialization (A := L.restrictScalars F) (j := j) hj he ?_ hi
  intro i
  exact critical_limit (moving_distinct hq) (fun a => second_pole hq (hm a))
    hu (hj ⟨_,he i⟩)

end Septic
