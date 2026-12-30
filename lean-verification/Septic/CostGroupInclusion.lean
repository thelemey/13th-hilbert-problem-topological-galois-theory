import Septic.CostCompositeGalois
import Septic.CostUniformRestriction

/-! Записка 60. §3. Вложение группы Галуа компоненты в G и принадлежность каждого спроектированного элемента. -/
namespace Septic.Cost
open Torus Descent IntermediateField
open scoped Classical IntermediateField
variable {k Ω P G : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    [Group G] [Finite G] {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] Ω}
    {E : IntermediateField k Ω} {d : ℕ}

theorem group_inclusion [CharZero k] [Normal E Ω] (hu : Function.Injective ρ)
    (he : base ρ j ≤ E) :
    ∃ i : (joined E j.fieldRange ≃ₐ[E] joined E j.fieldRange) →* G, Function.Injective i ∧
      ∀ a : G, a ∈ i.range ↔ ∃ s : Ω ≃ₐ[E] Ω, ∀ b, s (j b) = j (ρ a b) := by
  let M := joined E j.fieldRange
  letI : Normal E M := joined_normal (normal_over he)
  let π := AlgEquiv.restrictNormalHom (F:=↥E) (K₁:=Ω) M
  have hp : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective Ω
  choose p h using fun s : Ω ≃ₐ[E] Ω => uniform_restriction he (overBase E s) (overBase_fixes E s)
  have hh (s : Ω ≃ₐ[E] Ω) (b) : s (j b) = j (ρ (p s) b) := h s b
  let u : (Ω ≃ₐ[E] Ω) →* G := {
    toFun := p
    map_one' := hu (AlgEquiv.ext fun b => j.injective (by
      change j (ρ (p 1) b) = j (ρ 1 b)
      rw [← hh,map_one];rfl))
    map_mul' := fun s t => hu (AlgEquiv.ext fun b => j.injective (by
      change j (ρ (p (s*t)) b) = j (ρ (p s*p t) b)
      rw [← hh,AlgEquiv.mul_apply,hh t,hh s,map_mul,AlgEquiv.mul_apply])) }
  have hk (s) : π s = 1 ↔ u s = 1 := by
    unfold π
    rw [← joined_ker (E:=E) (L:=j.fieldRange)]
    constructor
    · intro hf
      apply hu
      apply AlgEquiv.ext
      intro b
      apply j.injective
      change j (ρ (p s) b) = j (ρ 1 b)
      rw [← hh,map_one]
      exact hf _ ⟨b,rfl⟩
    rintro hg _ ⟨b,rfl⟩
    change p s = 1 at hg
    change s (j b) = j b
    rw [hh,hg,map_one];rfl
  have hl : π.ker ≤ u.ker := fun s hs => (hk s).mp hs
  let i := π.liftOfSurjective hp ⟨u,hl⟩
  have hi (s) : i (π s) = p s :=
    π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨u,hl⟩ s
  refine ⟨i,?_,fun a => ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_one _).mpr
    intro b hb
    obtain ⟨s,rfl⟩ := hp b
    rw [hi] at hb
    exact (hk s).mpr hb
  · rintro ⟨b,rfl⟩
    obtain ⟨s,rfl⟩ := hp b
    rw [hi]
    exact ⟨s,hh s⟩
  rintro ⟨s,hs⟩
  exact ⟨π s,(hi s).trans (hu (AlgEquiv.ext fun b =>
    j.injective ((hh s b).symm.trans (hs b))))⟩

end Septic.Cost
