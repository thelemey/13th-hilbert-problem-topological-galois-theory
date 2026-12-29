import Septic.MatchTriple
import Septic.AmbientFixed

/-! Записка 50. Поле отношений однородных координат и его стабилизатор. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable {ι : Type} {s : ι → M}

noncomputable def coordinates (K : IntermediateField k M) (s : ι → M) :=
  K ⊔ adjoin k (Set.range (fun ij : ι × ι => s ij.1 / s ij.2))

theorem base_coordinates (K : IntermediateField k M) (s : ι → M) : K ≤ coordinates K s :=
  le_sup_left

theorem ratio_mem (K : IntermediateField k M) (s : ι → M) (i j : ι) :
    s i/s j ∈ coordinates K s :=
  (show adjoin k (Set.range (fun ij : ι × ι => s ij.1/s ij.2)) ≤ coordinates K s from
    le_sup_right) (subset_adjoin k _ ⟨(i,j),rfl⟩)

theorem coordinates_le (hk : K ≤ D) (hs : ∀ i j, s i/s j ∈ D) :
    coordinates K s ≤ D := by
  refine sup_le hk (adjoin_le_iff.mpr ?_)
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact hs i j

theorem coordinates_scale (σ : M ≃ₐ[D] M)
    (hs : coordinates K s ≤ D) : ∃ l : M, l ≠ 0 ∧ ∀ i, σ (s i) = l*s i := by
  by_cases hn : ∀ i, s i = 0
  · exact ⟨1,one_ne_zero,by simp [hn]⟩
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  have hh : σ (s j) ≠ 0 := (map_ne_zero σ).mpr hj
  refine ⟨σ (s j)/s j,div_ne_zero hh hj,fun i => ?_⟩
  have he : σ (s i/s j) = s i/s j := σ.commutes (⟨_,hs (ratio_mem K s i j)⟩ : D)
  rw [map_div₀,div_eq_div_iff hh hj] at he
  rw [div_mul_eq_mul_div,eq_div_iff hj,he,mul_comm]

theorem coordinates_le_of_scale [CharZero M] [IsAlgClosed M] (hk : K ≤ D)
    (h : ∀ σ : M ≃ₐ[D] M, ∃ l : M, l ≠ 0 ∧ ∀ i, σ (s i) = l*s i) :
    coordinates K s ≤ D := by
  refine coordinates_le hk (fun i j => fixed_over fun σ => ?_)
  obtain ⟨l,hl,he⟩ := h σ
  rw [map_div₀,he,he,mul_div_mul_left _ _ hl]

def entries (B : Frame M) : Fin 4 → M := ![B.a,B.b,B.c,B.e]

def branchQuad (B : Frame M) : Fin 3 → M :=
  ![B.a*B.c,B.a*B.e+B.b*B.c,B.b*B.e]

theorem entries_scale (σ : M ≃ₐ[D] M) (h : coordinates K (entries B) ≤ D) :
    ∃ l : M, l ≠ 0 ∧ σ B.a = l*B.a ∧ σ B.b = l*B.b ∧
      σ B.c = l*B.c ∧ σ B.e = l*B.e := by
  obtain ⟨l,hl,he⟩ := coordinates_scale σ h
  exact ⟨l,hl,he 0,he 1,he 2,he 3⟩

theorem critical_le [IsAlgClosed M] [CharZero M] (K : IntermediateField k M) (B : Frame M) :
    coordinates K (branchQuad B) ≤ coordinates K (entries B) := by
  apply coordinates_le_of_scale (base_coordinates K _)
  intro σ
  obtain ⟨l,hl,ha,hb,hc,he⟩ := entries_scale (K := K) (B := B) σ le_rfl
  refine ⟨l^2,pow_ne_zero _ hl,fun i => ?_⟩
  fin_cases i <;> simp [branchQuad,ha,hb,hc,he] <;> ring

end Septic.Descent
