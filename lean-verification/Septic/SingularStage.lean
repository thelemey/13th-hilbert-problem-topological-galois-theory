import Septic.PencilExtension
import Septic.SmallStage

/-! Записка 41, лемма 5. Ненулевая особая связь на полном
этапе степени не выше трёх. Предполагается лишь, что оба
значения лежат в одном поле степени семь. -/
namespace Septic
open Module IntermediateField Submodule
open scoped IntermediateField

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem relation_ambient (A : IntermediateField E Ω) (x y : A) (U : Mat3 E)
    (hu : relationMap E x y U = 0) : relationMap E (x : Ω) (y : Ω) U = 0 := by
  have he := congrArg A.val hu
  change A.val (∑ i, ∑ j, U i j • (x^i.val * y^j.val)) = _ at he
  simp only [map_sum,map_smul,map_mul,map_pow,map_zero] at he
  exact he

theorem singular_cubic [CharZero E] [IsAlgClosed Ω] {A : IntermediateField E Ω}
    [FiniteDimensional E A] (ha : finrank E A = 7) (x y : A) :
    ∃ (z : Ω) (a b c : E), z^3 + algebraMap E Ω a*z^2 + algebraMap E Ω b*z +
      algebraMap E Ω c = 0 ∧ SingularRelation E⟮z⟯ (x : Ω) (y : Ω) := by
  obtain ⟨U,V,hv,hu,h₁,h₂⟩ := relation_pencil ha x y
  have hr := relation_ambient A x y V h₂
  by_cases hd : V.det = 0
  · let B := E⟮(0 : Ω)⟯
    let φ := algebraMap E B
    refine ⟨0,0,0,0,by simp,φ.mapMatrix V,?_,?_,relation_extension B hr⟩
    · intro he
      apply hv
      ext i j
      apply φ.injective
      rw [Matrix.zero_apply,map_zero]
      exact congrArg (fun Z : Mat3 B => Z i j) he
    · rw [← RingHom.map_det,hd,map_zero]
  obtain ⟨a,b,c,hp⟩ := pencil_coefficients U V hd
  obtain ⟨z,hz⟩ := cubic_root (F := Ω) a b c
  let B := E⟮z⟯
  let t : B := ⟨z,mem_adjoin_simple_self E z⟩
  refine ⟨z,a,b,c,hz,singular_of_parameter hv hu (relation_ambient A x y U h₁) hr t (hp B t ?_)⟩
  apply B.val.injective
  simp only [map_add,map_mul,map_pow,map_zero]
  exact hz

variable {k : Type} [Field k] [Algebra k Ω] {K F : IntermediateField k Ω}
    {L : IntermediateField K Ω}

theorem singular_stage [CharZero Ω] [IsAlgClosed Ω] [IsGalois K L] (s : FullStage L F)
    (π : A7 ≃* (stageField L F ≃ₐ[F] stageField L F))
    {A : IntermediateField F Ω} [FiniteDimensional F A] (ha : finrank F A = 7) (x y : A) :
    ∃ B : IntermediateField F Ω, FullStage L (B.restrictScalars k) ∧
      Step F (B.restrictScalars k) ∧ FiniteDimensional F B ∧ finrank F B ≤ 3 ∧
      SingularRelation B (x : Ω) (y : Ω) := by
  obtain ⟨z,a,b,c,h,hz⟩ := singular_cubic ha x y
  obtain ⟨hi,hb⟩ := cubic_bound a b c h
  exact ⟨F⟮z⟯,s.cubic π a b c h,cubic_step a b c h,
    IntermediateField.adjoin.finiteDimensional hi,hb,hz⟩

end Septic
