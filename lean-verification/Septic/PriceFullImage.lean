import Septic.PriceCosetDescent
import Septic.PriceSixIndex

/-! Записка 58. §3. Ограничение автоморфизмов сохраняет большую простую группу. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}

theorem ambient_hom [Finite G] (hu : Function.Injective ρ) (he : base ρ j ≤ E) :
    ∃ π : (M ≃ₐ[E] M) →* G, ∀ σ a, σ (j a) = j (ρ (π σ) a) := by
  obtain ⟨p,hp⟩ := ambient_permutation hu he
  refine ⟨{ toFun := p, map_one' := ?_, map_mul' := ?_ },hp⟩
  · apply hu
    apply AlgEquiv.ext
    intro a
    apply j.injective
    change j (ρ (p 1) a) = j (ρ 1 a)
    rw [← hp,map_one]
    rfl
  change ∀ σ τ, p (σ*τ) = p σ * p τ
  intro σ τ
  apply hu
  apply AlgEquiv.ext
  intro a
  apply j.injective
  change j (ρ (p (σ*τ)) a) = j (ρ (p σ * p τ) a)
  rw [← hp,AlgEquiv.mul_apply,hp,hp,map_mul,AlgEquiv.mul_apply]

theorem ambient_index [Finite G] [IsAlgClosed M] [CharZero M]
    (hu : Function.Injective ρ) (_he : base ρ j ≤ E)
    {p : (M ≃ₐ[E] M) →* G} (hp : ∀ σ a, σ (j a) = j (ρ (p σ) a)) :
    p.range.index ∣ extensionDegree (base ρ j) E := by
  let B := (fixedField (p.range.map ρ)).map j
  have hb : base ρ j ≤ B := IntermediateField.map_mono j (field_le ρ p.range)
  have hc : B ≤ E := by
    rintro _ ⟨a,ha,rfl⟩
    apply fixed_over
    intro σ
    change σ (j a) = j a
    rw [hp,(mem_fixedField_iff _ _).mp ha _ ⟨_,⟨σ,rfl⟩,rfl⟩]
  have ht := degree_mul hb hc
  rw [show extensionDegree (base ρ j) B = p.range.index from (fixed_cost hu j _).1] at ht
  exact ⟨_,ht.symm⟩

theorem full_image [Finite G] [IsSimpleGroup G] [IsAlgClosed M] [CharZero M]
    (hu : Function.Injective ρ) (he : base ρ j ≤ E)
    (hp : 0 < extensionDegree (base ρ j) E) (hd : extensionDegree (base ρ j) E ≤ d)
    (hc : d.factorial < Nat.card G) :
    ∃ p : (M ≃ₐ[E] M) →* G, Function.Surjective p ∧ ∀ σ a, σ (j a) = j (ρ (p σ) a) := by
  obtain ⟨p,hp'⟩ := ambient_hom hu he
  have hi := (Nat.le_of_dvd hp (ambient_index hu he hp')).trans hd
  let φ := MulAction.toPermHom G (G ⧸ p.range)
  refine ⟨p,?_,hp'⟩
  rcases φ.normal_ker.eq_bot_or_eq_top with h|h
  · have hh := Nat.card_le_card_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp h)
    rw [Nat.card_perm,← Subgroup.index_eq_card] at hh
    exact (hc.not_ge (hh.trans (Nat.factorial_le hi))).elim
  intro g
  have ha : φ g = 1 := MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top _)
  have hy : (↑(g * 1) : G ⧸ p.range) = ↑(1 : G) :=
    DFunLike.congr_fun ha (↑(1 : G) : G ⧸ p.range)
  rw [mul_one] at hy
  have hm : g ∈ p.range := by simpa using QuotientGroup.eq.mp hy.symm
  exact hm

end Septic.Price
