import Septic.HasseDescendLabels
import Septic.NinetyParameter

/-! Записка 55. §7. Спуск критерия для одного корня из большей реализации с чётным действием. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {E M Ω R : Type} [Field E] [Field M] [Field Ω] [Field R] [Algebra E Ω]
    [Algebra R M] {x : Label → Ω} {y : Label → M} {a b c : E}
    (j : M →+* Ω) (π : A7 ≃* (M ≃ₐ[R] M))
    (hπ : ∀ g i, π g (y i) = y (g • i)) (hy : ∀ i, j (y i) = x i)
    (hE : ∀ u : E, ∃ d : R, j (algebraMap R M d) = algebraMap E Ω u)

def OneRootTest (R : Type) [Field R] [Algebra R M] (y : Label → M) (l : M) : Prop :=
  ∀ (i : Label) (w : M), w ∈ R⟮y i⟯ → Ninety.f l w ∈ Set.range (algebraMap R M) →
    w ∈ Set.range (algebraMap R M)

include hy hE

theorem lift_one_root {i : Label} {w : Ω} (hw : w ∈ E⟮x i⟯) :
    ∃ v ∈ R⟮y i⟯, j v = w := by
  refine adjoin_induction E (p:=fun u _ => ∃ v ∈ R⟮y i⟯, j v = u)
    ?_ ?_ ?_ ?_ ?_ hw
  · rintro _ (rfl : _ = x i)
    exact ⟨y i,mem_adjoin_simple_self _ _,hy i⟩
  · intro u
    obtain ⟨d,hd⟩ := hE u
    exact ⟨_,R⟮y i⟯.algebraMap_mem d,hd⟩
  · rintro _ _ _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨s+t,add_mem hs ht,map_add _ _ _⟩
  · rintro _ _ ⟨s,hs,rfl⟩
    exact ⟨s⁻¹,inv_mem hs,map_inv₀ _ _⟩
  · rintro _ _ _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨s*t,mul_mem hs ht,map_mul _ _ _⟩

include hπ in
theorem descend_test [IsAlgClosed Ω] [CharZero E] [CharZero Ω]
    (hx : RootLabels (algebraMap E Ω a) (algebraMap E Ω b) (algebraMap E Ω c) x)
    (hd : delta x ∈ Set.range (algebraMap E Ω)) {l : M}
    (ht : OneRootTest R y l) : OneRootTest E x (j l) := by
  rintro i w hw ⟨u,hu⟩
  obtain ⟨v,hv,rfl⟩ := lift_one_root j hy hE hw
  obtain ⟨d,he⟩ := hE u
  have hh : Ninety.f l v ∈ Set.range (algebraMap R M) := by
    refine ⟨d,j.injective ?_⟩
    rw [he,hu]
    simp [Ninety.f]
  obtain ⟨z,hz⟩ := ht i v hv hh
  have hi : E⟮x i⟯ ≤ labelField E x := adjoin.mono E _ _ (Set.singleton_subset_iff.mpr
    (Set.mem_range_self i))
  exact descend_labels j π hπ hy hE hx hd (hi hw) ⟨z,congrArg j hz⟩

end Septic.HasseWitt
