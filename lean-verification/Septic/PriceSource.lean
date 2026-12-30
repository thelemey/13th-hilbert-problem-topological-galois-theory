import Septic.PriceReduction
import Septic.PriceLinearization

/-! Записка 58. §2. Перенос координат линейного источника в выбранную компоненту. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}
variable {n : ℕ} {x : Fin n → P} {f : GroupAt j E →* G}

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

theorem coordinates_degree (ht : generated k x = ⊤) (j : P →ₐ[k] Ω)
    (E : IntermediateField k Ω) :
    finrank (generated k (intoJoin j E ∘ x)) (joinField j E) = sheets j E := by
  let L := joinField j E
  let i := L.val.restrictScalars k
  let A := generated k (intoJoin j E ∘ x)
  have he : A.map i = j.fieldRange := by
    rw [AlgHom.fieldRange_eq_map,← ht]
    unfold A generated
    rw [adjoin_map,adjoin_map,← Set.range_comp,← Set.range_comp]
    rfl
  have hh : (⊤ : IntermediateField k L).map i = E ⊔ j.fieldRange := by
    rw [← degree_base]
    change (⊤ : IntermediateField k L).map i = L.restrictScalars k
    ext z
    constructor
    · rintro ⟨b,_,rfl⟩
      exact b.property
    exact fun h => ⟨⟨z,h⟩,trivial,rfl⟩
  have hl := Monodromy.degree_map (show A ≤ ⊤ from le_top) i
  rw [he,hh] at hl
  have ha : (⊤ : IntermediateField A L).restrictScalars k = ⊤ := by ext;exact Iff.rfl
  rw [← ha,degree_restrict,IntermediateField.finrank_top'] at hl
  exact hl.symm

omit [Finite G] in
theorem Compatible.span (hc : Compatible ρ f) (hl : LinearAction ρ x)
    (g : GroupAt j E) (i : Fin n) :
    g ((intoJoin j E ∘ x) i) ∈ Submodule.span k (Set.range (intoJoin j E ∘ x)) := by
  rw [Function.comp_apply,← hc g]
  have h : intoJoin j E (ρ (f g) (x i)) ∈
      (Submodule.span k (Set.range x)).map (intoJoin j E).toLinearMap :=
    Submodule.mem_map_of_mem (hl (f g) i)
  rw [Submodule.map_span,← Set.range_comp] at h
  exact h

omit [Finite G] in
theorem Compatible.bundle [FiniteDimensional E (joinField j E)] [IsAlgClosed k] [CharZero Ω]
    (hc : Compatible ρ f) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hl : LinearAction ρ x) (hp : 0 < sheets j E)
    {U : IntermediateField k (joinField j E)} (h : Component E U) :
    ∃ τ : GroupAt j E →* (U ≃ₐ[k] U), Function.Injective τ ∧
      Over (downstairs (M:=joinField j E) (B:=E) k) τ ∧ Bundle τ (sheets j E) := by
  rw [← coordinates_degree ht] at hp ⊢
  letI : FiniteDimensional (generated k (intoJoin j E ∘ x)) (joinField j E) :=
    finite_of_finrank_pos hp
  exact h.bundle ((intoJoin j E).algebraicIndependent_iff (intoJoin j E).injective |>.mpr hi) (hc.span hl)

end Septic.Price
