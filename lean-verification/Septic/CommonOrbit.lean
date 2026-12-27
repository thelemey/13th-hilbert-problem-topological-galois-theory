import Septic.OrbitTransfer
import Septic.QuadraticLink
import Septic.RationalNormal

/-! Записка 41, §9. Два образующих с общей нумерацией принадлежат
одному полю степени семь. После кубического шага остаётся
присоединить не более двух квадратных корней. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    {π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)}
    {x y : Label → stageField L E}
    (hπ : PermutesSeven π x) (hx : Function.Injective x)
    (hy : PermutesSeven π y) (hi : Function.Injective y)

theorem orbit_outside_stage (hπ : PermutesSeven π x) (hx : Function.Injective x) :
    (x 0 : Ω) ∉ E := by
  intro h
  exact orbit_outside π hπ hx 0 (mem_bot.mpr ⟨⟨_,h⟩,Subtype.ext rfl⟩)

theorem same_field {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {M : IntermediateField E Ω} [IsGalois E M] {π : A7 ≃* (M ≃ₐ[E] M)}
    {x y : Label → M} (hπ : PermutesSeven π x) (hx : Function.Injective x)
    (hy : PermutesSeven π y) (hi : Function.Injective y) :
    ∃ (A : IntermediateField E Ω), finrank E A = 7 ∧
      ∃ u v : A, (u : Ω) = (x 0 : Ω) ∧ (v : Ω) = (y 0 : Ω) ∧
        u ∉ (⊥ : IntermediateField E A) ∧ v ∉ (⊥ : IntermediateField E A) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  let D := E⟮x 0⟯
  have hm : y 0 ∈ D := by
    rw [← IsGalois.fixedField_fixingSubgroup D,fixing_simple,mem_fixedField_iff]
    intro σ
    obtain ⟨g,rfl⟩ := π.surjective σ
    intro hg
    exact (hy g 0).trans (congrArg y (hx ((hπ g 0).symm.trans hg)))
  let u := liftAlgEquiv D ⟨x 0,mem_adjoin_simple_self E _⟩
  let v := liftAlgEquiv D ⟨y 0,hm⟩
  refine ⟨lift D,(liftAlgEquiv D).toLinearEquiv.finrank_eq.symm.trans (degree_seven π hπ hx 0),
    u,v,rfl,rfl,?_,?_⟩
  · intro h
    obtain ⟨a,ha⟩ := mem_bot.mp h
    exact orbit_outside π hπ hx 0 (mem_bot.mpr ⟨a,Subtype.ext (congrArg (lift D).val ha)⟩)
  · intro h
    obtain ⟨a,ha⟩ := mem_bot.mp h
    exact orbit_outside π hy hi 0 (mem_bot.mpr ⟨a,Subtype.ext (congrArg (lift D).val ha)⟩)

include hπ hx hy hi in
theorem common_orbit [CharZero Ω] [IsAlgClosed Ω] [IsGalois K L] (s : FullStage L E) :
    ∃ F : IntermediateField k Ω, E ≤ F ∧ FullStage L F ∧
      ∃ z, AfterSquareRoot F (x 0 : Ω) z ∧ AfterSquareRoot F (y 0 : Ω) z := by
  haveI := stage_galois L s.tower.le
  obtain ⟨A,hd,u,v,hu,hv,hn,hm⟩ := same_field hπ hx hy hi
  letI : FiniteDimensional E A := finite_of_finrank_pos (by omega)
  obtain ⟨B,hF,hs,_,_,z,hz,h₁,h₂⟩ := quadratic_link_stage s π hd hn hm
  let F := B.restrictScalars k
  have ho : z ∉ F := fun h => hz (mem_bot.mpr ⟨⟨z,h⟩,rfl⟩)
  refine ⟨F,hs.le,hF,z,?_,?_⟩
  · rw [← hu]
    exact rational_normal ho h₁
  · rw [← hv]
    exact rational_normal ho h₂

end Septic
