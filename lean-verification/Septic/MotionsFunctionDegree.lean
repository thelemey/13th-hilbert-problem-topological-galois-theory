import Septic.MotionsFiber

/-! Записка 61. §4. Степень расширения поля рациональных функций для произвольного непостоянного многочлена. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem common_derivative {K : Type} [Field K] [Algebra K Ω] {g p q : K[X]}
    (he : g = p * q) (hp : aeval u p = 0) (hq : aeval u q = 0) :
    aeval u (derivative g) = 0 := by
  rw [he,derivative_mul,map_add,map_mul,map_mul,hq,hp,mul_zero,zero_mul,add_zero]

theorem polynomial_degree [IsAlgClosed Ω] [CharZero M] (hz : Transcendental M z)
    (hp : 0 < P.natDegree) :
    finrank M⟮aeval z P⟯ M⟮aeval z P⟯⟮z⟯ = P.natDegree := by
  let K := M⟮aeval z P⟯
  let t : K := ⟨_,mem_adjoin_simple_self M (aeval z P)⟩
  let g := P.map (algebraMap M K) - C t
  have hd : g.natDegree = P.natDegree := by rw [show g = P.map (algebraMap M K) - C t from rfl,natDegree_sub_C,natDegree_map]
  have hn : g ≠ 0 := ne_zero_of_natDegree_gt (hd.symm ▸ hp : 0 < g.natDegree)
  have he (u : Ω) : aeval u g = 0 ↔ aeval u P = aeval z P := by
    rw [show g = P.map (algebraMap M K) - C t from rfl,map_sub,aeval_map_algebraMap,aeval_C,sub_eq_zero]
    rfl
  have ht := (he z).mpr rfl
  have hi : IsIntegral K z := IsAlgebraic.isIntegral ⟨g,hn,ht⟩
  obtain ⟨q,hq⟩ := minpoly.dvd K z ht
  have hq₀ : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hn)
  have hc : q.natDegree = 0 := by
    by_contra h
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)).ne'
    have hh := (he u).mp (by rw [hq,map_mul,hu,mul_zero])
    obtain ⟨σ,rfl⟩ := conjugate hz hp hh
    have hm : aeval (σ z) (minpoly K z) = 0 := by
      rw [← minpoly.algEquiv_eq σ z]
      exact minpoly.aeval _ _
    apply fiber_simple hz hp hh
    have hh' : aeval (σ z) (derivative g) = 0 := common_derivative hq hm hu
    rw [show g = P.map (algebraMap M K) - C t from rfl,map_sub,derivative_C,sub_zero,derivative_map,aeval_map_algebraMap] at hh'
    exact hh'
  change finrank K K⟮z⟯ = P.natDegree
  rw [IntermediateField.adjoin.finrank hi,← hd,hq,natDegree_mul (minpoly.ne_zero hi) hq₀,
    hc,add_zero]

end Septic.Motions
