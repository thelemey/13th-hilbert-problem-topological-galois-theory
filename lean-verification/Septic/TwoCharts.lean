import Septic.SingularPair
import Septic.ProjectiveReduction

/-! Записка 44, §§4–6. Если две редуцированные системы координат
совместно разделяют метки, нормирующая матрица не может выродиться
в обеих. Для одной инъективной системы можно взять её дважды. -/
namespace Septic
variable {M : Type} [Field M] {t w x : Label → M}
    {V : ValuationSubring M} {u v : Label → Resid V}

theorem Hamilton.avoid_two [CharZero M] (h : Hamilton x) (hn : ∃ i, x i ≠ 0) (p q : M) :
    ∃ i j, x i ≠ p ∧ x i ≠ q ∧ x j ≠ p ∧ x j ≠ q ∧ x i ≠ x j := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,k,l,hj,hk,hkj,hl,hlj,hlk⟩ := h.four hi
  by_contra! he
  have cover : ∃ r, ∀ n, x n = p ∨ x n = q ∨ x n = r := by
    by_cases hz : ∃ m, x m ≠ p ∧ x m ≠ q
    · obtain ⟨m,hp,hq⟩ := hz
      refine ⟨x m,fun n => or_iff_not_imp_left.mpr fun h₁ =>
        or_iff_not_imp_left.mpr fun h₂ => he n m h₁ h₂ hp hq⟩
    · push Not at hz
      exact ⟨0,fun n => or_iff_not_imp_left.mpr fun h₁ => .inl (hz n h₁)⟩
  obtain ⟨r,hr⟩ := cover
  have h₁ := hr i
  have h₂ := hr j
  have h₃ := hr k
  have h₄ := hr l
  clear he hr
  grind

theorem hamilton_two_charts [CharZero M] (hx : Hamilton x) (hn : ∃ i, x i ≠ 0)
    (ht : WeakPair t x) (hw : WeakPair w x)
    (hi : ∀ i j, t i = t j → w i = w j → i = j) :
    Hamiltonian t ∨ Hamiltonian w := by
  rcases ht.dichotomy with ht|⟨a,p,hp⟩
  · exact .inl (ht.hamiltonian hx)
  rcases hw.dichotomy with hw|⟨b,q,hq⟩
  · exact .inr (hw.hamiltonian hx)
  obtain ⟨i,j,hip,hiq,hjp,hjq,hij⟩ := hx.avoid_two hn p q
  exact False.elim (hij (congrArg x (hi i j
    (((hp i).resolve_right hip).trans ((hp j).resolve_right hjp).symm)
    (((hq i).resolve_right hiq).trans ((hq j).resolve_right hjq).symm))))

theorem reduce_two_charts [CharZero (Resid V)] (hx : Hamilton x) (hn : ∃ i, x i ≠ 0)
    (ht : ProjectivePair t x) (hw : ProjectivePair w x)
    (hu : ∀ i, Reduces V (t i) (u i)) (hv : ∀ i, Reduces V (w i) (v i))
    (hi : ∀ i j, u i = u j → v i = v j → i = j) :
    Hamiltonian u ∨ Hamiltonian v := by
  obtain ⟨_,_,_,hy,hh,hy'⟩ := hx.integral V hn
  exact hamilton_two_charts hh hy' (ht.reduce hu hy) (hw.reduce hv hy) hi

theorem reduce_injective [CharZero (Resid V)] (hx : Hamilton x) (hn : ∃ i, x i ≠ 0)
    (ht : ProjectivePair t x) (hu : ∀ i, Reduces V (t i) (u i)) (hi : Function.Injective u) :
    Hamiltonian u :=
  (reduce_two_charts hx hn ht ht hu hu (fun _ _ h _ => hi h)).elim id id

end Septic
