import Septic.MonodromyRecover

/-! Записка 53. §7. Цена восстановления нуля через степень неподвижного поля стабилизатора. -/
namespace Septic.Monodromy
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {K E D F₁ F₀ R B : IntermediateField k X} {L : IntermediateField K X}
variable {Γ Y : Type} [Group Γ] [Finite Γ] [Field Y] [Algebra k Y]
    {ρ : A7 →* (X ≃ₐ[k] X)} {σ : Γ →* (X ≃ₐ[k] X)}
    {τ : Γ →* (Y ≃ₐ[k] Y)} {j : Y →ₐ[k] X}
    {Q : IntermediateField k D} {π : A7 ≃* (D ≃ₐ[Q] D)}

theorem degree_map {A B : IntermediateField k Y} (h : A ≤ B) (j : Y →ₐ[k] X) :
    extensionDegree (A.map j) (B.map j) = extensionDegree A B := by
  have hh : A.map j ≤ B.map j := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,h hx,rfl⟩
  rw [degree_eq h,degree_eq hh]
  letI : Algebra A B := (inclusion h).toAlgebra
  letI : Algebra (A.map j) (B.map j) := (inclusion hh).toAlgebra
  exact (Algebra.finrank_eq_of_equiv_equiv (equivMap A j).toRingEquiv (equivMap B j).toRingEquiv
    (by ext;rfl)).symm

theorem below_pos (τ : Γ →* (Y ≃ₐ[k] Y)) (H : Subgroup Γ) :
    0 < extensionDegree (below τ ⊤) (below τ H) := by
  let U := (⊤ : Subgroup Γ).map τ
  letI : Finite U := Finite.of_surjective
    (fun g : Γ => (⟨τ g,g,trivial,rfl⟩ : U)) (by
      rintro ⟨_,g,_,rfl⟩
      exact ⟨g,rfl⟩)
  letI : FiniteDimensional (below τ ⊤) Y :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield U Y) Y)
  exact finrank_pos

omit [Finite Γ] in
theorem below_anti (τ : Γ →* (Y ≃ₐ[k] Y)) {H J : Subgroup Γ} (h : H ≤ J) :
    below τ J ≤ below τ H :=
  (le_below τ).mpr (h.trans ((le_below τ).mp le_rfl))

theorem price [CharZero X] [IsGalois Q D]
    (hp : ∀ g (x : D), (π g x).val = ρ g x.val)
    (h : FieldChain L D F₁ F₀)
    (hf : F₁ ≤ below ρ ⊤)
    (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x)) (hl : L.restrictScalars k ≤ below σ ⊤)
    (hi : Function.Injective τ) (hj : ∀ g y, σ g (j y) = j (τ g y))
    (ht : ∀ g y, ρ g (j y) = j y)
    (hpos : 0 < extensionDegree K F₁)
    (J : Subgroup Γ) (h₀ : F₀ ≤ below σ J) :
    let E := below ρ ⊤ ⊓ below σ ⊤
    let R := below τ (fixes σ D)
    R ≤ below τ J ∧ D ≤ below σ ⊤ ⊔ R.map j ∧
    E ⊔ R.map j = E ⊔ Q.map D.val ∧
    E ⊔ R.map j ≤ E ⊔ F₁ ∧ E ⊔ F₁ ≤ E ⊔ F₀ ∧ E ⊔ F₀ ≤ below σ J ∧
    extensionDegree (E ⊔ R.map j) (E ⊔ F₁) ≤ 3 ∧ extensionDegree (E ⊔ F₁) (E ⊔ F₀) ∣ 8 ∧
    extensionDegree E (E ⊔ F₀) ≤ 24 * extensionDegree (below τ ⊤) R := by
  intro E R
  have he := recover hp h hf hc hl hi hj ht
  have hB : (below τ ⊤).map j ≤ E := by
    refine le_inf ((le_below ρ).mpr ?_) ((le_below σ).mpr ?_)
    · rintro g _ _ ⟨a,_,rfl⟩
      exact ht g a
    · rw [fixes_map hj,fixes_below hi]
  have hb : below τ ⊤ ≤ R := below_anti τ le_top
  have hR : 0 < extensionDegree ((below τ ⊤).map j) (R.map j) := by
    rw [degree_map hb]
    exact below_pos τ _
  have hJ : below σ ⊤ ≤ below σ J := below_anti σ le_top
  have hD : D ≤ below σ J := h.inside.trans (sup_le (hl.trans hJ) (h.last.trans h₀))
  obtain ⟨_,ha,hm,hc',_,hd,_⟩ := chain_change h hpos he
  refine ⟨below_anti τ ((le_below σ).mp hD),?_,(quotient_composite hc hp hi hj ht).symm,
    ha,hm,sup_le (inf_le_right.trans hJ) h₀,hc',hd,?_⟩
  · rw [← composite hi hj]
    exact (le_below σ).mpr le_rfl
  · have hh := coefficient_bound h hpos he hB hR
    rw [degree_map hb] at hh
    exact hh

end Septic.Monodromy
