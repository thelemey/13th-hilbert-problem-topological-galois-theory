import Septic.MotionsNormalize
import Septic.FixedWitness

/-! Записка 61. §6. Действие на аффинных классах и алгебраичность над полем инвариантов без требования точности действия. -/
namespace Septic.Motions
open Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k E G : Type} [Field k] [Field E] [Group G] [Algebra k E]
    {n : ℕ} {y : Fin n → E} {i j : Fin n} {ρ : G →* (E ≃ₐ[k] E)}

theorem renormalize (hj : y j ≠ y i) (a b l : Fin n) :
    normed (normed y i j) a b l = normed y a b l := by
  simp only [normed,← sub_div,sub_sub_sub_cancel_right]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hj) _ _

theorem class_stable (hj : y j ≠ y i)
    (hy : ∀ g l, ∃ u, ρ g (y l) = y u) (g : G) :
    ∀ a ∈ adjoin k (Set.range (normed y i j)), ρ g a ∈ adjoin k (Set.range (normed y i j)) := by
  let T := adjoin k (Set.range (normed y i j))
  have hm (l) : normed y i j l ∈ T := subset_adjoin _ _ (Set.mem_range_self _)
  suffices hh : T ≤ T.comap (ρ g).toAlgHom from fun _ ha => hh ha
  apply adjoin_le_iff.mpr
  rintro _ ⟨l,rfl⟩
  obtain ⟨u,hu⟩ := hy g i
  obtain ⟨v,hv⟩ := hy g j
  obtain ⟨r,hr⟩ := hy g l
  change ρ g (normed y i j l) ∈ T
  have he : ρ g (normed y i j l) = normed y u v r := by
    rw [normed,map_div₀,map_sub,map_sub,hu,hv,hr];rfl
  rw [he,← renormalize hj]
  exact div_mem (sub_mem (hm r) (hm u)) (sub_mem (hm v) (hm u))

theorem descend_fixed [Finite G] {T : Type} [Field T] [Algebra T E]
    {D : IntermediateField k E} (hs : ∀ g, ∀ a ∈ D, ρ g a ∈ D)
    (hf : ∀ a ∈ D, (∀ g, ρ g a = a) → IsAlgebraic T a) :
    ∀ a ∈ D, IsAlgebraic T a := by
  letI := restrictAction ρ D hs
  let K := FixedPoints.subfield G D
  intro a ha
  have hh : IsAlgebraic K (⟨a,ha⟩ : D) := Algebra.IsAlgebraic.isAlgebraic _
  refine transport_algebraic D.val.toRingHom ?_ hh
  intro c
  exact hf c.val.val c.val.property fun g => congrArg Subtype.val (c.property g)

end Septic.Motions
