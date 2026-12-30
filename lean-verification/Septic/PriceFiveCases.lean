import Septic.PriceTwoSheets
import Septic.PriceFailure

/-! Записка 58. §§5–7. Нарушение оценки (3) сводится к пяти оставшимся группам. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {G : Type} [Group G] [Finite G] [Algebra k P]
    {j : P →ₐ[k] Ω} {ρ : G →* (P ≃ₐ[k] P)}
variable {n : ℕ} {x : Fin n → P} {f : GroupAt j E →* G}

open Equiv

omit [Finite G] in
theorem on_seven {r c : ℕ} (hr : (r = 6 ∧ c = 30) ∨ (r = 7 ∧ c = 42))
    {σ : G →* Perm (Fin r)} (hi : Function.Injective σ) :
    ∃ π : G →* Perm Label, Function.Injective π := by
  rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩
  · let S : Set Label := {0}
    let e : splitPerms S ≃* (Perm (Fin 1) × Perm (Fin 6)) :=
      splitLabels (s:=S) (n:=1) (by simp [S])
    let j := MonoidHom.inr (Perm (Fin 1)) (Perm (Fin 6))
    have hj : Function.Injective j := fun _ _ he => congrArg Prod.snd he
    exact ⟨(splitPerms S).subtype.comp (e.symm.toMonoidHom.comp (j.comp σ)),
      (splitPerms S).subtype_injective.comp (e.symm.injective.comp (hj.comp hi))⟩
  exact ⟨σ,hi⟩

inductive FiveCases (H : Type) [Group H] (m : ℕ) : Prop where
  | pair (e : H ≃* (Perm (Fin 2) × Perm (Fin 5))) (hm : m = 4)
  | altSix (e : H ≃* alternatingGroup (Fin 6)) (hm : m = 6)
  | symSix (e : H ≃* Perm (Fin 6)) (hm : m = 12)
  | altSeven (e : H ≃* A7) (hd : 6 ∣ m) (hm : m < 60)
  | symSeven (e : H ≃* Perm Label) (hd : 12 ∣ m) (hm : m < 120)

theorem five_cases [Algebra k M] [IsAlgClosed k] [CharZero k] [CharZero M]
    {m : ℕ} {σ : G →* Perm Label} (hi : Function.Injective σ)
    (h : CurveField k M) {τ : G →* (M ≃ₐ[k] M)} (hu : Function.Injective τ)
    (hp : 0 < m) (hb : Bundle τ m) (hr : Remaining G m) : FiveCases G m := by
  cases hr with
  | small _ hl hm => exact (hl.not_ge (two_sheets hi h hu hp hm hb)).elim
  | plane hc hm =>
    have := two_sheets hi h hu hp hm.le hb
    omega
  | pair e hm => exact .pair e hm
  | altSix e hm => exact .altSix e hm
  | symSix e hm => exact .symSix e hm
  | altSeven e hd hm => exact .altSeven e hd hm
  | symSeven e hd hm => exact .symSeven e hd hm

set_option maxHeartbeats 800000 in
theorem large_failure [IsAlgClosed k] [CharZero k] [CharZero Ω]
    {r c : ℕ} (hr : (r = 6 ∧ c = 30) ∨ (r = 7 ∧ c = 42))
    {σ : G →* Equiv.Perm (Fin r)} (hσ : Function.Injective σ)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he 1) (hbad : c * extensionDegree (base ρ j) E < Nat.card G) :
    0 < sheets j E ∧ c * sheets j E < Nat.card (GroupAt j E) ∧
    FiveCases (GroupAt j E) (sheets j E) ∧
    ∃ (φ : GroupAt j E →* G) (U : IntermediateField k (joinField j E)),
      Function.Injective φ ∧ Compatible ρ φ ∧ PriceFormula ρ j E φ.range ∧ Component E U ∧
      ∃ τ : GroupAt j E →* (U ≃ₐ[k] U), Function.Injective τ ∧
        Over (downstairs (M:=joinField j E) (B:=E) k) τ ∧ Bundle τ (sheets j E) := by
  obtain ⟨hs,hw,hr',φ,U,hφ,hc,hh,hU,τ,hτ,ho,hb⟩ :=
    failure_cases hr hσ hi ht hu hl he hp hd hbad
  letI : Finite (GroupAt j E) := Finite.of_injective φ hφ
  obtain ⟨π,hπ⟩ := on_seven hr (σ:=σ.comp φ) (hσ.comp hφ)
  exact ⟨hs,hw,five_cases hπ hU.curve hτ hs hb hr',φ,U,hφ,hc,hh,hU,τ,hτ,ho,hb⟩

end Septic.Price
