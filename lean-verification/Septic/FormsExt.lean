import Septic.TopForm

/-! Записка 40, §2. Отображение над k задаётся на всех формах
значениями на a·dy₁∧…∧dyᵣ. Линейность над полем функций не требуется. -/
namespace Septic
open Module Cardinal
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {n r : ℕ} {x : Fin n → M} (hx : IsTranscendenceBasis k x)

omit [CharZero M] in
theorem finite_coordinates (ht : Algebra.trdeg k M = n) :
    ∃ x : Fin n → M, IsTranscendenceBasis k x := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis k M
  have hh : #(Fin n) ≤ #s := by rw [hb.cardinalMk_eq_trdeg,ht,Cardinal.mk_fin]
  obtain ⟨v⟩ := (Cardinal.le_def _ _).mp hh
  exact ⟨_,(hb.1.comp v v.injective).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [ht])⟩

include hx in
theorem forms_ext {V : Type} [AddCommGroup V] [Module k V]
    {f g : Forms k M r →ₗ[k] V}
    (he : ∀ (a : M) (y : Fin r → M), f (a • wedge k y) = g (a • wedge k y)) : f = g := by
  obtain ⟨b,hb⟩ := differential_basis hx
  let L := (exteriorPower.ιMulti M r (M := Ω[M⁄k])).toMultilinearMap
  have hL (a : M) (w : Fin r → Ω[M⁄k]) : f (a • L w) = g (a • L w) := by
    let c (i : Fin r) (j : Fin n) := b.equivFun (w i) j
    have hw : w = fun i => ∑ j, c i j • b j := by
      funext i
      exact (b.sum_repr (w i)).symm
    rw [hw,L.map_sum (fun i j => c i j • b j),Finset.smul_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [L.map_smul_univ (fun i => c i (s i)) (fun i => b (s i)),smul_smul,hb]
    exact he _ (x ∘ s)
  apply LinearMap.ext
  intro w
  have hw : w ∈ Submodule.span M (Set.range L) := by
    rw [show Submodule.span M (Set.range L) = ⊤ from exteriorPower.ιMulti_span M r Ω[M⁄k]]
    trivial
  suffices ∀ a : M, f (a • w) = g (a • w) by simpa only [one_smul] using this 1
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨y,rfl⟩ a
    exact hL a y
  · simp
  · intro y z _ _ hy hz a
    rw [smul_add,map_add,map_add,hy,hz]
  · intro a z _ hz u
    rw [smul_smul,hz]

end Septic
