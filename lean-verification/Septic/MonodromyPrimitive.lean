import Septic.MonodromyPrice

/-! Записка 53. §7. Точная верхняя граница цепочки. При отсутствии промежуточного поля пара порождает весь шаг. -/
namespace Septic.Monodromy
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {K E D F₁ F₀ R B : IntermediateField k X} {L : IntermediateField K X}
variable {Γ Y : Type} [Group Γ] [Finite Γ] [Field Y] [Algebra k Y]
    {ρ : A7 →* (X ≃ₐ[k] X)} {σ : Γ →* (X ≃ₐ[k] X)}
    {τ : Γ →* (Y ≃ₐ[k] Y)} {j : Y →ₐ[k] X}
    {Q : IntermediateField k D} {π : A7 ≃* (D ≃ₐ[Q] D)}

variable (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x))
    (hi : Function.Injective τ) (hj : ∀ g y, σ g (j y) = j (τ g y))
    (ht : ∀ g y, ρ g (j y) = j y)
include hc hi hj ht

theorem step_field (J : Subgroup Γ) :
    (below ρ ⊤ ⊓ below σ ⊤) ⊔ (below τ J).map j = below ρ ⊤ ⊓ below σ J := by
  have he : (below τ J).map j ≤ below ρ ⊤ := by
    apply (le_below _).mpr
    rintro g _ _ ⟨x,_,rfl⟩
    exact ht g x
  rw [joint_composite σ hc he,fixes_map hj,fixes_below hi]

variable [CharZero X] [IsGalois Q D]
    (hp : ∀ g (x : D), (π g x).val = ρ g x.val)
    (h : FieldChain L D F₁ F₀)
    (hf : F₀ ≤ below ρ ⊤)
    (hl : L.restrictScalars k ≤ below σ ⊤) (hpos : 0 < extensionDegree K F₁)
    {J : Subgroup Γ} (h₀ : F₀ ≤ below σ J)
include hp h hf hl hpos h₀

theorem coefficient_chain :
    let E := below ρ ⊤ ⊓ below σ ⊤
    let R := below τ (fixes σ D)
    R ≤ below τ J ∧ D ≤ below σ ⊤ ⊔ R.map j ∧
    E ⊔ R.map j = E ⊔ Q.map D.val ∧ E ⊔ R.map j ≤ E ⊔ F₁ ∧
    E ⊔ F₁ ≤ E ⊔ F₀ ∧ E ⊔ F₀ ≤ E ⊔ (below τ J).map j ∧
    extensionDegree (E ⊔ R.map j) (E ⊔ F₁) ≤ 3 ∧ extensionDegree (E ⊔ F₁) (E ⊔ F₀) ∣ 8 ∧
    extensionDegree E (E ⊔ F₀) ≤ 24 * extensionDegree (below τ ⊤) R := by
  obtain ⟨a,b,c,d,e,f,g,t⟩ := price hp h (h.last.trans hf) hc hl hi hj ht hpos J h₀
  refine ⟨a,b,c,d,e,?_,g,t⟩
  rw [step_field hc hi hj ht]
  exact le_inf (sup_le inf_le_left hf) f

theorem primitive_pair (hn : ¬ D ≤ below σ ⊤)
    (hm : ∀ A, below τ ⊤ ≤ A → A ≤ below τ J → A = below τ ⊤ ∨ A = below τ J) :
    let E := below ρ ⊤ ⊓ below σ ⊤
    below τ (fixes σ D) = below τ J ∧
    E ⊔ F₁ = E ⊔ (below τ J).map j ∧ E ⊔ F₀ = E ⊔ (below τ J).map j := by
  obtain ⟨a,b,_,d,e,f,_⟩ := coefficient_chain hc hi hj ht hp h hf hl hpos h₀
  rcases hm _ (below_anti τ le_top) a with he|he
  · rw [he,← composite hi hj] at b
    exact (hn b).elim
  · rw [he] at d
    exact ⟨he,le_antisymm (e.trans f) d,le_antisymm f (d.trans e)⟩

end Septic.Monodromy
