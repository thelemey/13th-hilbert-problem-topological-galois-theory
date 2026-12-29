import Septic.FinitePart
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 53. Прообраз порождённой подгруппы малых рангов и его нормальность. -/
namespace Septic.Monodromy
open Module Subgroup
open scoped Classical
variable {Γ H k V : Type} [Group Γ] [Group H] [Field k]
    [AddCommGroup V] [Module k V]

def low (r : H → ℕ) (n : ℕ) : Subgroup H := Subgroup.closure {g | r g < n}

theorem low_le {r : H → ℕ} {n : ℕ} {J : Subgroup H} :
    low r n ≤ J ↔ ∀ g, r g < n → g ∈ J := by
  rw [low,Subgroup.closure_le]
  exact ⟨fun h g hg => h hg,fun h g hg => h g hg⟩

theorem low_mono (r : H → ℕ) {n m : ℕ} (hm : n ≤ m) : low r n ≤ low r m :=
  Subgroup.closure_mono (fun _ hg => lt_of_lt_of_le hg hm)

theorem low_preimage (φ : Γ →* H) (hφ : Function.Surjective φ) (r : H → ℕ)
    (hr : r 1 = 0) {n : ℕ} (hn : 0 < n) :
    (low r n).comap φ = low (r ∘ φ) n := by
  have he : (low (r ∘ φ) n).map φ = low r n := by
    rw [low,low,MonoidHom.map_closure]
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · obtain ⟨y,rfl⟩ := hφ x
      exact fun hy => ⟨y,hy,rfl⟩
  rw [← he]
  apply comap_map_eq_self
  intro g hg
  apply Subgroup.subset_closure
  change r (φ g) < n
  rw [MonoidHom.mem_ker.mp hg,hr]
  exact hn

theorem low_normal (r : H → ℕ) (n : ℕ)
    (hr : ∀ a g, r (a*g*a⁻¹) = r g) : (low r n).Normal := by
  constructor
  intro x hx a
  let c := (MulAut.conj a).toMonoidHom
  have h : low r n ≤ (low r n).comap c := by
    apply low_le.mpr
    intro g hg
    apply Subgroup.subset_closure
    change r (a*g*a⁻¹) < n
    rw [hr]
    exact hg
  exact h hx

end Septic.Monodromy

/-! Записка 53. Подгруппа, порождённая преобразованиями с малым рангом отклонения от единицы. -/
namespace Septic.Monodromy
open Module Subgroup
open scoped Classical
variable {Γ H k V : Type} [Group Γ] [Group H] [Field k]
    [AddCommGroup V] [Module k V]

noncomputable def changeMap (ρ : H →* (V ≃ₗ[k] V)) (g : H) : V →ₗ[k] V :=
  (ρ g).toLinearMap - LinearMap.id

noncomputable def defect (ρ : H →* (V ≃ₗ[k] V)) (g : H) :=
  finrank k (LinearMap.range (changeMap ρ g))

theorem defect_one (ρ : H →* (V ≃ₗ[k] V)) : defect ρ 1 = 0 := by
  have he : changeMap ρ 1 = 0 := by ext v;simp [changeMap]
  rw [defect,he,LinearMap.range_zero,finrank_bot]

variable [FiniteDimensional k V]

theorem defect_le (ρ : H →* (V ≃ₗ[k] V)) {a g t : H} (he : a*g = t*a) :
    defect ρ g ≤ defect ρ t := by
  let L := (ρ a).toLinearMap.comp (LinearMap.range (changeMap ρ g)).subtype
  have hm (x) : L x ∈ LinearMap.range (changeMap ρ t) := by
    obtain ⟨y,hy⟩ := x.property
    refine ⟨ρ a y,?_⟩
    change ρ t (ρ a y) - ρ a y = ρ a x.val
    rw [← hy]
    change ρ t (ρ a y) - ρ a y = ρ a (ρ g y-y)
    have hh := congrArg (fun p => ρ p y) he
    change ρ (a*g) y = ρ (t*a) y at hh
    rw [map_mul,map_mul] at hh
    rw [map_sub]
    exact congrArg (fun z => z - ρ a y) hh.symm
  let f := L.codRestrict (LinearMap.range (changeMap ρ t)) hm
  have hi : Function.Injective f := by
    intro x y hh
    exact Subtype.ext ((ρ a).injective (congrArg (fun z : LinearMap.range (changeMap ρ t) =>
      z.val) hh))
  exact LinearMap.finrank_le_finrank_of_injective hi

theorem defect_conj (ρ : H →* (V ≃ₗ[k] V)) (a g : H) :
    defect ρ (a*g*a⁻¹) = defect ρ g := by
  exact le_antisymm (defect_le ρ (a:=a⁻¹) (by rw [← mul_assoc,inv_mul_cancel_left]))
    (defect_le ρ (a:=a) (by rw [inv_mul_cancel_right]))

theorem normal_operator (ρ : H →* (V ≃ₗ[k] V)) (n : ℕ) :
    (low (defect ρ) n).Normal := low_normal _ _ (defect_conj ρ)

end Septic.Monodromy
