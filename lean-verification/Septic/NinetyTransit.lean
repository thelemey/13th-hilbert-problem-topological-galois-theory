import Septic.NinetyMonodromy

/-! Записка 52. Неприводимость и транзитивность без предположений о порождающих инерции. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Equiv MulAction
variable [CharZero M] [IsAlgClosed k] [IsGalois k⟮s⟯ M]

noncomputable def over (l : k) (s : M) : Polynomial k⟮s⟯ :=
  poly (algebraMap k k⟮s⟯ l) ⟨s,mem_adjoin_simple_self k s⟩

omit [CharZero M] [IsAlgClosed k] [IsGalois k⟮s⟯ M] in
theorem over_zero (he : f (algebraMap k M l) x = s) : aeval x (over l s) = 0 := by
  simp only [over,poly,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C]
  exact sub_eq_zero.mpr he

variable (h : CurveField k M) (hs : Transcendental k s)
include h hs

theorem minimal (he : f (algebraMap k M l) x = s) : over l s = minpoly k⟮s⟯ x := by
  have hi := IsGalois.integral k⟮s⟯ x
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (poly_monic _ _)
  · exact minpoly.dvd _ _ (over_zero he)
  rw [← IntermediateField.adjoin.finrank hi,single_degree h hs he,poly_degree]

theorem transitive (hp : sevenPolynomial z = poly (algebraMap k M l) s)
    (hi : Function.Injective z) : IsPretransitive (group k s z) Label := by
  constructor
  intro i j
  have hh : aeval (z j) (minpoly k⟮s⟯ (z i)) = 0 := by
    rw [← minimal h hs (root hp i)]
    exact over_zero (root hp j)
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root'
    (IsGalois.integral k⟮s⟯ (z i)).isAlgebraic hh
  obtain ⟨g,hg,hg'⟩ := permuting hp hi σ
  exact ⟨⟨g,hg⟩,hi ((hg' i).symm.trans hσ)⟩

end Septic.Ninety
