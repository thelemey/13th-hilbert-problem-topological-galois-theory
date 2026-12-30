import Septic.MotionsRationalPencil

/-! Записка 61. §4. Степень расширения, задаваемого произвольной несократимой рациональной функцией. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem fraction_degree [IsAlgClosed Ω] [CharZero M] (hz : Transcendental M z)
    (hs : Distinct P Q) (hc : IsCoprime P Q) :
    let K := M⟮aeval z P / aeval z Q⟯
    finrank K K⟮z⟯ = max P.natDegree Q.natDegree := by
  intro K
  let t := aeval z P / aeval z Q
  let c := AdjoinSimple.gen M t
  let g := P.map (algebraMap M K) - C c * Q.map (algebraMap M K)
  have ht := hs.transcendental hz
  have hd : g.natDegree = max P.natDegree Q.natDegree :=
    pencil_max (show Transcendental M c from fun ha => ht (ha.algHom K.val)) P Q
  have hn : g ≠ 0 := hs.ne c
  have he (u : Ω) : aeval u g = 0 ↔ aeval u P = t * aeval u Q := by
    unfold g
    rw [map_sub,map_mul,aeval_map_algebraMap,aeval_map_algebraMap,aeval_C,sub_eq_zero]
    rfl
  have hg := (he z).mpr (div_mul_cancel₀ _ (hs.denom hz)).symm
  have hi : IsIntegral K z := IsAlgebraic.isIntegral ⟨g,hn,hg⟩
  obtain ⟨q,hq⟩ := minpoly.dvd K z hg
  have hq₀ : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hn)
  have hdeg : q.natDegree = 0 := by
    by_contra h
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)).ne'
    have hh := (he u).mp (by rw [hq,map_mul,hu,mul_zero])
    have huq : aeval u Q ≠ 0 := by
      intro hx
      exact (aeval_ne_zero_of_isCoprime hc u).resolve_left (by rw [hh,hx,mul_zero];simp) hx
    have hu' := (div_eq_iff huq).mpr hh
    have htu := trans_of_ratio (show Transcendental M (aeval u P / aeval u Q) by rw [hu'];exact ht)
    obtain ⟨σ,rfl⟩ := hs.conjugate hz hu'
    have hm : aeval (σ z) (minpoly K z) = 0 := by
      rw [← minpoly.algEquiv_eq σ z]
      exact minpoly.aeval _ _
    have hh' : aeval (σ z) (derivative g) = 0 := common_derivative hq hm hu
    unfold g at hh'
    rw [derivative_sub,derivative_C_mul,derivative_map,derivative_map,map_sub,map_mul,
      aeval_map_algebraMap,aeval_map_algebraMap,aeval_C,sub_eq_zero] at hh'
    apply hs.wronskian hc
    apply transcendental_iff_injective.mp htu
    rw [map_mul,map_mul,hh,hh']
    change t * _ * _ = t * _ * _
    ring
  rw [IntermediateField.adjoin.finrank hi,← hd,hq,natDegree_mul (minpoly.ne_zero hi) hq₀,
    hdeg,add_zero]

end Septic.Motions
