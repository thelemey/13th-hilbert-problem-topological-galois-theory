import Septic.MatchingNet
import Septic.QuadTargets

/-! Записка 50. Лемма 2 для произвольных дробей степени не выше двух. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {z w : Label → M} {L R : Fin 3 → Vec M} {B C : Presentation M}

theorem distinct_meet (h : Values L t z) (h' : Values R t w) (hz : Function.Injective z)
    (hw : Function.Injective w) (hd : ¬ProjectivePair z w) : meet L R ≠ 0 :=
  fun hm => hd (projective_of_meet h h' hz hw hm)

theorem Singular.unique [CharZero M] (h : Singular t u) (ht : Function.Injective t)
    (hu : Function.Injective u) (hs : NoSix t u)
    (h₁ : Values B.l t z) (h₂ : Values B.r u z) (h₃ : Values C.l t w) (h₄ : Values C.r u w)
    (hz : Function.Injective z) (hw : Function.Injective w) : ProjectivePair z w := by
  by_contra hn
  have hn' : ¬ProjectivePair w z := fun he => hn he.symm
  have n₁ := distinct_meet h₁ h₃ hz hw hn
  have n₂ := distinct_meet h₂ h₄ hz hw hn
  have n₃ := distinct_meet h₃ h₁ hw hz hn'
  have n₄ := distinct_meet h₄ h₂ hw hz hn'
  have hb := Values.through (B:=B) h₁ h₂ hz
  have hc := Values.through (B:=C) h₃ h₄ hw
  obtain ⟨a,ha,ha'⟩ := parallel n₁ n₂ (h.cross hb hc)
  obtain ⟨b,hb',hb''⟩ := parallel n₃ n₄ (h.cross hc hb)
  obtain ⟨s,hc',hnet⟩ := matched_net h₁ h₂ h₃ h₄ hz n₁ n₃ ha hb' ha' hb''
  exact hs.excludes ht hu hc' hnet

variable {n : ℕ} {Z : Fin n → Label → M} [CharZero M]

theorem Outputs.at_most_one_of_singular (h : Outputs t u Z) (ht : Function.Injective t)
    (hu : Function.Injective u) (hs : NoSix t u) (hh : Singular t u) : n ≤ 1 := by
  obtain ⟨B,_,hl,hr,_⟩ := h.present
  by_contra! h'
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,h'⟩
  have he := h.distinct i j (hh.unique ht hu hs (hl i) (hr i) (hl j) (hr j) (h.inj i) (h.inj j))
  exact absurd (congrArg Fin.val he) (by change (0:ℕ) ≠ 1;decide)

theorem Outputs.three (h : Outputs t u Z) (ht : Function.Injective t)
    (hu : Function.Injective u) (hs : NoSix t u) : n ≤ 3 := by
  by_cases hh : Singular t u
  · exact (h.at_most_one_of_singular ht hu hs hh).trans (by decide)
  unfold Singular at hh
  push Not at hh
  obtain ⟨W,hW,hw⟩ := hh
  exact h.bound ht hu hs hW hw

end Septic.Descent
