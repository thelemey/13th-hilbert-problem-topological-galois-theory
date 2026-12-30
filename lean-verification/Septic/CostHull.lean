import Septic.CostFixed
import Septic.TorusAxesCost

/-! Записка 60. §2. Помещение всех сопряжённых башен в одно конечное расширение Галуа. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {k Ω P : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    {K E F : IntermediateField k Ω} {u : List ℕ}
    {n : ℕ} {x : Fin n → P} {j : P →ₐ[k] Ω} {τ : A →* (P ≃ₐ[k] P)}
    {ρ : G →* (P ≃ₐ[k] P)} {φ : A →* G}

variable [CharZero k] [CharZero Ω] [IsAlgClosed k]
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hφ : Function.Injective φ) (hd : Diagonal (ρ.comp φ) x)

include hi ht hu hφ hd

omit [CharZero Ω] in
theorem finite_indices (hk : K = base ρ j)
    (hm : FiniteDimensional K Ω) (hg : IsGalois K Ω) (he : K ≤ E)
    (hr : Route E F u) (hf : ∀ b, j b ∈ F) :
    IndexSum A u.sum (extensionDegree K E) := by
  subst K
  refine diagonal_indices hi ht (hu.comp hφ : Function.Injective (ρ.comp φ)) hd
    (base_le ρ j) (fun a b hb => fixes_base (φ a) b hb) he hr ?_
  intro s b
  obtain ⟨g,hg⟩ := full_normal s b
  rw [hg]
  exact hf _

theorem closed_indices [IsAlgClosed Ω] (he : base ρ j ≤ E)
    (hp : 0 < extensionDegree (base ρ j) E) (hr : Route E F u) (hf : ∀ b, j b ∈ F) :
    IndexSum A u.sum (extensionDegree (base ρ j) E) := by
  have hh : 0 < extensionDegree (base ρ j) F := by
    rw [← degree_mul he hr.le]
    exact Nat.mul_pos hp hr.degree
  obtain ⟨M,hl,hm,hg⟩ := finite_hull (he.trans hr.le) hh
  let f : P →ₐ[k] M := j.codRestrict M.toSubalgebra fun b => hl (hf b)
  have heq : restrict ((he.trans hr.le).trans hl) = base ρ f := by
    apply lift_injective M
    rw [lift_restrict]
    change base ρ j = (base ρ f).map M.val
    rw [base,base,IntermediateField.map_map]
    rfl
  rw [← degree_within he (hr.le.trans hl)]
  refine finite_indices hi ht hu hφ hd heq hm hg ?_ (hr.within hl)
    (fun b => (mem_restrict hl _).mpr (hf b))
  exact fun a h => (mem_restrict _ _).mpr (he ((mem_restrict _ _).mp h))

theorem tower_indices (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hr : Route E F u) (hf : ∀ b, j b ∈ F) :
    IndexSum A u.sum (extensionDegree (base ρ j) E) := by
  let M := AlgebraicClosure Ω
  let l := IsScalarTower.toAlgHom k Ω M
  have ha : (base ρ j).map l = base ρ (l.comp j) := by rw [base,base,IntermediateField.map_map]
  have hl := map_mono l he
  have hh := Monodromy.degree_map he l
  rw [ha] at hl hh
  rw [← hh]
  exact closed_indices hi ht hu hφ hd hl (by rwa [hh]) (hr.map l)
    fun b => ⟨_,hf b,rfl⟩

end Septic.Cost
