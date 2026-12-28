import Septic.SignCondition

/-! Записка 48. Для проверки полноты суммы и квадратного
условия можно работать в любом алгебраическом поле, содержащем
семь вложений и выбранные корни с общим множителем. -/
namespace Septic
open Module
variable {k E A : Type} [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [CharZero E] [Algebra.IsAlgebraic E A]
variable {M : Type} [Field M] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [Algebra.IsAlgebraic E M] (σ : Label ↪ (A →ₐ[E] M))

theorem sign_condition_of_root [CharZero M] [FiniteDimensional E A]
    (hd : finrank E A = 7) (ht : Algebra.trdeg k E = 3) {z : A} (hz : z ≠ 0)
    (hi : Function.Injective (slots σ z)) (hr : crossRank k (slots σ z) = 3)
    (hw : logSpan k (slots σ z) ⊔ timesSpan (slots σ z) (logSpan k (slots σ z)) = ⊤)
    {v : Label → M} {r : M} (hs : r ≠ 0) (he : ∀ i, v i^2 = r*slots σ z i)
    (hv : crossRank k v = 1) : SignCondition k σ z := by
  have hh : elementW k E z ⊔ timesSpan z (elementW k E z) = ⊤ := by
    rw [← splitSpan_top σ hd,splitSpan_sup,splitSpan_times,split_W σ ht]
    exact hw
  have hu := (element_dimensions σ hd hz ht hi hr).2.mpr hh
  have hm := (rank_one_iff_split_U σ hd hz ht hi hr hs he).mp hv
  exact ⟨hz,hi,hr,hh,fun _ h hn => line_descent σ hd hu hz h hn hm hs he⟩

theorem timesSpan_scale {v : Label → M} (W : Submodule M (Label → M))
    {s : M} (hs : s ≠ 0) : timesSpan (fun i => s*v i) W = timesSpan v W := by
  ext u
  rw [mem_timesSpan,mem_timesSpan]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,W.smul_mem s hw,funext fun i => by simp; ring⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,W.smul_mem s⁻¹ hw,funext fun i => by simp; field_simp⟩

end Septic
