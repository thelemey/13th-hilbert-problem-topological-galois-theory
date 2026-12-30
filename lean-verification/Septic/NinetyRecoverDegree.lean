import Septic.NinetyRecoverRegular

/-! Записка 52. §8. Из восстановления базы получаем делимость на степень поля сечения без формулы индекса скрученной кривой. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
open Descent Price.Scalar
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K Y F : IntermediateField k Ω}
variable {B D M N : Type} [Field B] [Field D] [Field M] [Field N]
    [Algebra B D] [Algebra D M] [Algebra D N] [Algebra k M] [Algebra M Ω]
    [Algebra B Ω] [Algebra D Ω] [IsScalarTower k M Ω] [IsScalarTower D M Ω]
    [IsScalarTower B D Ω]

theorem compositum_le {P : Type} [Field P] [Algebra P Ω] (h : K ≤ F)
    (hi : ∀ a : P, algebraMap P Ω a ∈ F) : compositumWith K P ≤ F := by
  rw [compositumWith,restrictScalars_adjoin_eq_sup]
  apply sup_le h
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨a,rfl⟩
  exact hi a

set_option maxHeartbeats 650000 in
theorem degree_from_recovery [IsAlgClosed Ω] [CharZero Ω] [CharZero D]
    [Normal B D] [FiniteDimensional D N] (hc : algebraicClosure D M = ⊥)
    (hK : ∀ a ∈ K, ∃ m : M, algebraMap M Ω m = a)
    (h : K ≤ Y) (hp : 0 < extensionDegree K Y)
    (hr : ∀ a : B, algebraMap B Ω a ∈ Y)
    (j : N →ₐ[D] Ω) {w : Label → N} (hw : adjoin D (Set.range w) = ⊤)
    (hy : ∀ a, j (w a) ∈ Y) :
    finrank D N ∣ extensionDegree K Y := by
  let U := (IsScalarTower.toAlgHom k M Ω).fieldRange
  have hd (a : D) : algebraMap D Ω a ∈ U :=
    ⟨algebraMap D M a,(IsScalarTower.algebraMap_apply D M Ω a).symm⟩
  let F := compositumWith K B
  have hf : K ≤ F := base_compositum B _
  have hf' : F ≤ Y := compositum_le h hr
  have hf'' : F ≤ U := by
    refine compositum_le (fun _ hx => hK _ hx) ?_
    intro a
    rw [IsScalarTower.algebraMap_apply B D Ω]
    exact hd _
  have hu : compositumWith F D ≤ U := compositum_le hf'' hd
  rw [← degree_mul hf hf'] at hp ⊢
  refine dvd_mul_of_dvd_right (dvd_trans ?_ (compositum_dvd D (mem_compositum K (P:=B))
    hf' (Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne')))) _
  exact section_dvd hc (mem_compositum F (P:=D)) (fun _ ha => hu ha) j hw hy

end Septic.Ninety
