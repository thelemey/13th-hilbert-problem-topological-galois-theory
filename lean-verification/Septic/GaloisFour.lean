import Septic.CriticalList

/-! Записка 51. Действие на четырёх прообразах, включая точку на бесконечности. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}
variable {K : Type} [Field K] [Algebra K F]

def movedFrame {L : Type} [Field L] (σ : F →+* L) (B : Frame F) : Frame L :=
  ⟨σ B.a,σ B.b,σ B.c,σ B.e,by
    rw [← map_mul,← map_mul,← map_sub]
    exact (map_ne_zero_iff σ σ.injective).mpr B.det⟩

theorem moved_data {L : Type} [Field L] (σ : F →+* L) (B : Frame F) :
    criticalData (movedFrame σ B) = σ ∘ criticalData B := by
  have he (i) : branchQuad (movedFrame σ B) i = σ (branchQuad B i) := by
    fin_cases i <;> simp [branchQuad,movedFrame]
  funext i
  simp only [criticalData,projectiveData,he,Function.comp_apply,map_div₀]

theorem moved_pre (σ : F ≃+* F) (B : Frame F) (s : F) :
    pre (movedFrame σ.toRingHom B) (σ s) = (pre B s).map σ := by
  have ha : slope (movedFrame σ.toRingHom B) (σ s) = σ (slope B s) := by
    simp [movedFrame,slope]
  have hb : offset (movedFrame σ.toRingHom B) (σ s) = σ (offset B s) := by
    simp [movedFrame,offset]
  unfold pre
  rw [ha,hb]
  by_cases hn : slope B s = 0 <;> simp [rootOf,hn]

theorem moved_support (σ : F ≃+* F) (B : Frame F) (s : F) :
    supportFour (movedFrame σ.toRingHom B) (σ s) =
      (supportFour B s).image (Option.map σ) := by
  simp only [supportFour,image_insert,image_singleton,← moved_pre,map_neg,map_one]

theorem RegularFour.move (h : RegularFour s) (σ : F ≃+* F) : RegularFour (σ s) :=
  ⟨(map_ne_zero_iff _ σ.injective).mpr h.nz,by simpa using σ.injective.ne h.ne,
    by simpa using σ.injective.ne h.neg⟩

theorem moved_special (σ : F ≃+* F) :
    (special F).image (Option.map σ) = special F := by simp [special]

theorem special_reflect (σ : F ≃+* F) (hh : special F ⊆ S.image (Option.map σ)) :
    special F ⊆ S := by
  have he := image_mono (f:=Option.map σ.symm) hh
  rw [moved_special,image_image] at he
  have hi : Option.map σ.symm ∘ Option.map σ = id := by
    funext a
    cases a <;> simp
  rwa [hi,image_id] at he

end Septic.Parameters
