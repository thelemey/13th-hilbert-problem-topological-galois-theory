import Septic.CrossAction
import Septic.FiniteFrame

/-! Записка 45, §8. Любое двойное отношение четырёх разных меток
трансцендентно при реализации A₇ над алгебраически замкнутой базой. -/
namespace Septic
open IntermediateField MulAction
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y t : Label → M}

def FreeCross (k : Type) [Field k] [Algebra k M] (t : Label → M) : Prop :=
  ∀ i a b c, i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c → b ≠ c →
    Transcendental k (cross t i a b c)

theorem free_cross [IsAlgClosed k] (r : Realizes k y) (hi : Function.Injective y) :
    FreeCross k y := by
  intro i a b c h₁ h₂ h₃ h₄ h₅ h₆
  have he : Function.Injective ![a,b,c,i] := by
    intro m n h
    fin_cases m <;> fin_cases n <;> simp_all
  let v : Fin 4 ↪ Label := ⟨![0,1,2,3],by decide⟩
  let w : Fin 4 ↪ Label := ⟨![a,b,c,i],he⟩
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label 4 :=
    isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq A7 v w
  have hv (l) : g • v l = w l := DFunLike.congr_fun hg l
  obtain ⟨σ,hσ⟩ := r g
  have hs : σ (normalized y 3) = cross y i a b c := by
    change σ (normalized y (v 3)) = cross y (w 3) (w 0) (w 1) (w 2)
    rw [map_normalized hσ]
    congr 1
    · exact hv 3
    · exact hv 0
    · exact hv 1
    · exact hv 2
  rw [← hs]
  intro ha
  have hb := (isAlgebraic_algHom_iff σ.toAlgHom σ.injective).mp ha
  have hm := mem_algebraicClosure_iff.mpr hb
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hm
  exact normalized_outside r hi hm

theorem FreeCross.projective (h : FreeCross k y) (he : ProjectivePair y t) :
    FreeCross k t := by
  obtain ⟨a,b,c,d,hd,hu⟩ := he
  have hs : fractional a b c d ∘ y = t := by
    funext i
    exact (div_eq_iff (hu.finite hd i)).mpr ((hu i).symm.trans (mul_comm _ _))
  rw [← hs]
  intro i j l n
  rw [cross_fractional hd (hu.finite hd)]
  exact h i j l n

end Septic
