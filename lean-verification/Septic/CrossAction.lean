import Septic.NormalizedPoints
import Septic.SmallField

/-! Записка 41, лемма 4. Устойчивость и точность действия на
поле двойных отношений. Для нетривиальности достаточно одного
трёхцикла с тремя неподвижными нормирующими точками. -/
namespace Septic
open IntermediateField Equiv

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k M] [Algebra E M] {y : Label → M}

theorem map_normalized {σ : M ≃ₐ[E] M} {g : A7}
    (hy : ∀ i, σ (y i) = y (g • i)) (j : Label) :
    σ (normalized y j) = cross y (g • j) (g • 0) (g • 1) (g • 2) := by
  simp only [normalized,cross,map_div₀,map_mul,map_sub,hy]

theorem normalized_outside (r : Realizes E y) (hi : Function.Injective y) :
    normalized y 3 ∉ (⊥ : IntermediateField E M) := by
  let g : A7 := ⟨swap 3 4 * swap 3 5, (Perm.isThreeCycle_swap_mul_swap_same
    (by decide : (3 : Label) ≠ 4) (by decide : (3 : Label) ≠ 5)
    (by decide : (4 : Label) ≠ 5)).mem_alternatingGroup⟩
  have h₀ : g • (0 : Label) = 0 := by decide
  have h₁ : g • (1 : Label) = 1 := by decide
  have h₂ : g • (2 : Label) = 2 := by decide
  have h₃ : g • (3 : Label) = 5 := by decide
  obtain ⟨σ,hσ⟩ := r g
  intro hh
  obtain ⟨a,ha⟩ := mem_bot.mp hh
  have he := σ.commutes a
  rw [ha,map_normalized hσ,h₀,h₁,h₂,h₃] at he
  exact normalized_ne hi (i := 5) (j := 3) (by decide) (by decide) (by decide) he

variable [Algebra k E] [IsScalarTower k E M] (ρ : A7 ≃* (M ≃ₐ[E] M))

theorem cross_stable (hy : PermutesSeven ρ y) (hi : Function.Injective y) :
    ∀ g : A7, ∀ z ∈ crossField k y, ρ g z ∈ crossField k y := by
  intro g z hz
  let D := crossField k y
  let σ := (ρ g).restrictScalars k
  have hl : D ≤ D.comap σ.toAlgHom := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change ρ g (normalized y i) ∈ D
    rw [map_normalized (hy g)]
    exact cross_mem k hi _ _ _ _
  exact hl hz

theorem cross_faithful [IsGalois E M] (hy : PermutesSeven ρ y) (hi : Function.Injective y) :
    ∀ g : A7, (∀ z ∈ crossField k y, ρ g z = z) → g = 1 :=
  faithful_of_moved ρ (crossField k y) (cross_stable ρ hy hi)
    (subset_adjoin k _ (Set.mem_range_self 3))
    (normalized_outside (E := E) (fun g => ⟨ρ g,hy g⟩) hi)

end Septic
