import Septic.ArrowPresentation

/-! Записка 47. Смена базиса в общей двумерной цели.
Масштабы двух дробей допускаются независимо. -/
namespace Septic.Diagram
variable {M : Type} [Field M]

def changeFrame (u v U V w : Vec M) : Vec M := area w v • U + area u w • V

theorem changeFrame_self (u v w : Vec M) :
    changeFrame u v u v w = area u v • w := by
  ext <;> simp [changeFrame,area] <;> ring

theorem changeFrame_matrix (u v U V : Vec M) :
    ∃ a b c d : M, a*d-b*c = area u v * area U V ∧
      ∀ w, transform a b c d w = changeFrame u v U V w := by
  refine ⟨v.2*U.1-u.2*V.1,u.1*V.1-v.1*U.1,v.2*U.2-u.2*V.2,u.1*V.2-v.1*U.2,?_,?_⟩
  · simp [area]; ring
  · intro w
    ext <;> simp [transform,changeFrame,area] <;> ring

theorem changeFrame_area (u v U V x y : Vec M) :
    area (changeFrame u v U V x) (changeFrame u v U V y) =
      area u v * area U V * area x y := by
  obtain ⟨a,b,c,d,he,ht⟩ := changeFrame_matrix u v U V
  rw [← he,← ht,← ht]
  simp [transform,area]
  ring

theorem changeFrame_right {u v U V w W : Vec M} {l : M}
    (hu : area u w = l*area U W) (hv : area v w = l*area V W) :
    changeFrame u v U V w = (l * area U V) • W := by
  have he : area w v = l * area W V := by unfold area at *; linear_combination -hv
  rw [changeFrame,he,hu,mul_smul,mul_smul,mul_smul,← smul_add]
  exact congrArg (l • ·) (changeFrame_self U V W)

theorem area_ext {u v x y : Vec M} (hn : area u v ≠ 0)
    (hu : area x u = area y u) (hv : area x v = area y v) : x = y := by
  have hh : area u x = area u y := by unfold area at *; linear_combination -hu
  have he : area u v • x = area u v • y := by
    rw [← changeFrame_self,← changeFrame_self,changeFrame,changeFrame,hv,hh]
  exact smul_right_injective _ hn he

end Septic.Diagram
