import Septic.SquareConjugacy

/-! Записка 45. Применение над полем определения нормальной формы.
Если нормировка возможна над базой, замена базы не требуется. -/
namespace Septic
open IntermediateField Polynomial Module
open scoped IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E B : IntermediateField k Ω} {L : IntermediateField K Ω}
    {M : IntermediateField B Ω} {π : A7 ≃* (M ≃ₐ[B] M)}
    {x y : Label → M} {z : Label → Ω} {P Q : E[X]}

variable [CharZero k] [CharZero Ω] [IsAlgClosed k] [IsAlgClosed Ω]

theorem square_genus [IsGalois B M] (hx : PermutesSeven π x) (hi : Function.Injective x)
    (hh : Hamilton (M.val ∘ x)) (hr : crossRank k (M.val ∘ x) = 3)
    (hu : Algebra.trdeg k Ω = 3) (hf : B.FG) (hle : E ≤ B)
    (h : FractionValues P Q (M.val ∘ x) z) (hz : crossRank k z = 2)
    (hs : OneSquare B (x 0 : Ω) (z 0)) :
    15 ≤ targetGenus (M.val.restrictScalars k) z := by
  let j := M.val.restrictScalars k
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite B M
  have hr' : crossRank k x = 3 := (crossRank_map j x).symm.trans hr
  have ht : Algebra.trdeg k M = 3 :=
    le_antisymm ((trdeg_le_of_injective j j.injective).trans_eq hu)
      (hr'.symm.trans_le (crossRank_le k x))
  obtain ⟨w,hw,rfl⟩ := h.transport hle hx
  have hw' : crossRank k w = 2 := (crossRank_map j w).symm.trans hz
  obtain ⟨t,ha,hb,hc,hd⟩ := square_conjugacy hx hi hw hr' hw' hs
  have ha' : Realizes k t := fun g => ⟨(π g).restrictScalars k,ha g⟩
  have he : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hi.ne (by decide : (0 : Label) ≠ 1) ((he 0).trans (he 1).symm)
  have hu' : HasHamilton t := ⟨x,Hamilton.of_map M.val.toRingHom hh,he,hc⟩
  refine target_genus j ha' hb (finite_stage_fg M hf) ht hu ((hc.rank_eq k).trans hr')
    hu' ?_ hz
  have hj := hd.map j.toRingHom
  rw [show (fun i => (j ∘ t) i ^ 2) = j ∘ (fun i => t i ^ 2) from
    funext fun i => (map_pow j (t i) 2).symm]
  exact hj

end Septic
