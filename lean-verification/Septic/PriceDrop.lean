import Septic.PriceOrbit

/-! Записка 58. §2. Строгое убывание конечной степени трансцендентности при нетривиальном факторе. -/
namespace Septic.Price
open MvPolynomial Cardinal
open scoped Classical
variable {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B]

omit [IsDomain B] in
theorem injective_of_lift {ι : Type} [Finite ι] (f : A →ₐ[K] B)
    {x : ι → A} (hi : AlgebraicIndependent K (f ∘ x)) (ht : Algebra.trdeg K A ≤ #ι) :
    Function.Injective f := by
  let D := Algebra.adjoin K (Set.range x)
  have he : IsTranscendenceBasis K x :=
    (hi.of_comp f).isTranscendenceBasis_of_trdeg_le_of_finite ht
  letI : Algebra.IsAlgebraic D A := he.isAlgebraic
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  by_contra hn
  obtain ⟨r,hr,c,hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=D) b).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  have hz : f r.val = 0 := by
    change f (algebraMap D A r) = 0
    rw [hc,map_mul,hb,zero_mul]
  have hm : r.val ∈ (aeval x : MvPolynomial ι K →ₐ[K] A).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact r.property
  obtain ⟨p,hp⟩ := hm
  change aeval x p = r.val at hp
  have hp' : p = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp hi
    rw [map_zero]
    change aeval (fun i => f (x i)) p = 0
    rw [← comp_aeval,AlgHom.comp_apply,hp,hz]
  rw [hp',map_zero] at hp
  exact hr (Subtype.ext hp.symm)

theorem strict_drop (f : A →ₐ[K] B) (hs : Function.Surjective f)
    (hn : ¬ Function.Injective f) (ht : Algebra.trdeg K A < ℵ₀) :
    Algebra.trdeg K B < Algebra.trdeg K A := by
  obtain ⟨ι,y,hy⟩ := exists_isTranscendenceBasis' K B
  have he := hy.cardinalMk_eq_trdeg
  letI : Finite ι := mk_lt_aleph0_iff.mp
    (he.trans_lt ((trdeg_le_of_surjective f hs).trans_lt ht))
  choose x hx using fun i => hs (y i)
  by_contra! h
  exact hn (injective_of_lift f (x:=x) (by rw [show f ∘ x = y from funext hx];exact hy.1)
    (h.trans_eq he.symm))

end Septic.Price
