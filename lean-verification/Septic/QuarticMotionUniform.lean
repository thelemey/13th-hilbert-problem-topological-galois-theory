import Septic.QuarticMotionInitialUnique

/-! Записка 62. §8. Один параметр и заданное поле вычетов для ограничения нормирования. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}

structure Uniform (ρ : K →+* Resid V) (h : M) (F : IntermediateField K M) : Prop where
  mem : h ∈ F
  nonzero : h ≠ 0
  centered : Reduces V h 0
  base : ∀ a : K, Reduces V (algebraMap K M a) (ρ a)
  expansion : ∀ x ∈ F, x ≠ 0 → ∃ n a, InitialForm ρ h x n a

theorem Uniform.residues {F : IntermediateField K M} (H : Uniform ρ h F) :
    {t | ∃ x ∈ F, Reduces V x t} = Set.range ρ := by
  ext t
  constructor
  · rintro ⟨x,hx,ht⟩
    by_cases hz : x = 0
    · subst x
      exact ⟨0,(map_zero ρ).trans ((Reduces.zero V).unique ht)⟩
    obtain ⟨n,a,hn⟩ := H.expansion x hx hz
    rw [hn.residue H.nonzero H.centered ht]
    split
    · exact Set.mem_range_self _
    exact ⟨0,map_zero _⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,F.algebraMap_mem a,H.base a⟩

theorem uniform_of_algebra (hh : h ≠ 0) (h₀ : Reduces V h 0)
    (hb : ∀ a : K, Reduces V (algebraMap K M a) (ρ a))
    (hm : h ∈ Algebra.adjoin K s)
    (he : ∀ x ∈ Algebra.adjoin K s, x ≠ 0 → ∃ n a, InitialForm ρ h x n a) :
    Uniform ρ h (adjoin K s) := by
  have hl : Algebra.adjoin K s ≤ (adjoin K s).toSubalgebra := Algebra.adjoin_le (subset_adjoin K s)
  refine ⟨hl hm,hh,h₀,hb,?_⟩
  intro z hz hn
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_adjoin_iff_div.mp hz
  obtain ⟨n,a,ha⟩ := he x hx (by intro h;rw [h,zero_div] at hn;contradiction)
  obtain ⟨m,b,hb⟩ := he y hy (by intro h;rw [h,div_zero] at hn;contradiction)
  exact ⟨_,_,ha.div hh hb⟩

end Septic.QuarticMotion
