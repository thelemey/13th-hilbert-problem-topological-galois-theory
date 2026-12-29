import Septic.HasseCharacter
import Septic.HasseOrdering
import Septic.HasseInfinity

/-! Записка 55. §5. Согласование нумераций с кратностями и единственность нетривиальной перестановки над двойным корнем. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open Cycles

theorem match_roots {x y : Label → k} (h : sevenPolynomial x = sevenPolynomial y) :
    ∃ e : Perm Label, ∀ i, x (e i) = y i := by
  have hn (a : k) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,Ninety.fiber_card,Ninety.fiber_card,h]
  let e (a) := Fintype.equivOfCardEq (hn a)
  exact ⟨(sigmaFiberEquiv y).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv x)),
    fun i => (e (y i) ⟨i,rfl⟩).property⟩

theorem relabel {x y : Label → k} {g h : Perm Label} {t : Fin 18}
    (hx : FiberAction t x g) (hy : FiberAction t y h) :
    ∃ u : Perm Label, FiberAction t x u ∧ u.sign = h.sign ∧
      ∀ m, countFixed u m = countFixed h m := by
  obtain ⟨e,he⟩ := match_roots (hx.1.trans hy.1.symm)
  refine ⟨e.permCongr h,⟨hx.1,fun i => ?_⟩,Perm.sign_permCongr e h,count_transfer e h⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  simp [he,hy.2]

variable [CharP k 17] [IsAlgClosed k] {x : Label → k} {g u : Perm Label} {t : Fin 18}

theorem unique_transposition (hx : FiberAction t x g)
    (hu : ∀ i, x (u i) = x i) (hn : u ≠ 1) :
    ∃ i j : Label, i ≠ j ∧ x i = x j ∧
      ∀ v : Perm Label, (∀ l, x (v l) = x l) → v ≠ 1 → v = swap i j := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ i := not_forall.mp (fun h => hn (Equiv.ext h))
  let j := u i
  have hij : i ≠ j := hi.symm
  have he := hx.1
  split at he
  · exact (hi (distinct_top he (hu i))).elim
  have hs := (isolated he hij (hu i).symm).2
  refine ⟨i,j,hij,(hu i).symm,fun v hv hne => ?_⟩
  have hf (l : Label) (hli : l ≠ i) (hlj : l ≠ j) : v l = l := by
    by_contra hb
    exact hs l hli hlj (v l) hb (hv l).symm
  have hm (l : Label) (hl : l = i ∨ l = j) : v l = i ∨ v l = j := by
    by_contra! h
    have hh := v.injective (hf (v l) h.1 h.2)
    rw [hh] at h
    exact hl.elim h.1 h.2
  have hcase : v i = j ∧ v j = i := by
    rcases hm i (.inl rfl) with ha|ha <;> rcases hm j (.inr rfl) with hb|hb
    · exact (hij (v.injective (ha.trans hb.symm))).elim
    · apply (hne _).elim
      apply Equiv.ext
      intro l
      by_cases hl : l = i
      · subst l;exact ha
      by_cases hl' : l = j
      · subst l;exact hb
      exact hf _ hl hl'
    · exact ⟨ha,hb⟩
    exact (hij (v.injective (ha.trans hb.symm))).elim
  apply Equiv.ext
  intro l
  by_cases hl : l = i
  · subst l;rw [hcase.1,swap_apply_left]
  by_cases hl' : l = j
  · subst l;rw [hcase.2,swap_apply_right]
  rw [hf _ hl hl',swap_apply_of_ne_of_ne hl hl']


end Wedges

end Septic.HasseWitt
