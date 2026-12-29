import Septic.PairedCritical

/-! Записка 51. Выбор прообраза единицы и представителя второй пары. -/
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

noncomputable def fourSigns (s : F) : Finset F := {1,-1,s,-s}

noncomputable def otherSign (s v : F) := if v^2 = 1 then s else 1

theorem signs_bound (s : F) : (fourSigns s).card ≤ 4 := by
  apply (card_insert_le _ _).trans
  have hh := card_insert_le (-1:F) ({s,-s} : Finset F)
  have he := card_insert_le s ({-s} : Finset F)
  rw [card_singleton] at he
  omega

theorem choose_unit (h : RegularFour s) (he : pairing B s = pairing G t) :
    ∃ v ∈ fourSigns s, v ≠ 0 ∧ pre B v = pre G 1 ∧ duo B (otherSign s v) = duo G t := by
  unfold pairing duo at he
  rcases pair_exchange he with ⟨hl,hr⟩|⟨hr,hl⟩
  · rcases pair_exchange hl with ⟨hu,_⟩|⟨_,hu⟩
    · exact ⟨1,by simp [fourSigns],one_ne_zero,hu,by simpa [otherSign,duo] using hr⟩
    exact ⟨-1,by simp [fourSigns],neg_ne_zero.mpr one_ne_zero,hu,by simpa [otherSign,duo] using hr⟩
  rcases pair_exchange hl with ⟨hu,_⟩|⟨_,hu⟩
  · exact ⟨s,by simp [fourSigns],h.nz,hu,by simpa [otherSign,duo,h.square_ne] using hr⟩
  exact ⟨-s,by simp [fourSigns],neg_ne_zero.mpr h.nz,hu,
    by simpa [otherSign,duo,h.square_ne] using hr⟩

theorem other_square (h : duo B u = duo G t) :
    let T := transition G B
    ((T.c*u+T.e)*t)^2 = (T.a*u+T.b)^2 := by
  unfold duo at h
  rcases pair_exchange h with ⟨hu,_⟩|⟨hu,_⟩
  · exact congrArg (fun z : F => z^2) (pre_transition hu)
  have he := congrArg (fun z : F => z^2) (pre_transition hu)
  simpa only [mul_neg,neg_sq] using he

theorem transition_rows (G B : Frame F) :
    let T := transition G B
    let Δ := B.a*B.e-B.b*B.c
    Δ*G.a = T.a*B.a+T.b*B.c ∧ Δ*G.b = T.a*B.b+T.b*B.e ∧
    Δ*G.c = T.c*B.a+T.e*B.c ∧ Δ*G.e = T.c*B.b+T.e*B.e := by
  simp only [transition]
  exact ⟨by ring,by ring,by ring,by ring⟩

end Septic.Parameters
