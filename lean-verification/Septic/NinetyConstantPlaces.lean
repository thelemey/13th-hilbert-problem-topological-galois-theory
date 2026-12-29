import Septic.NinetyBaseFree

/-! Записка 52. При расширении констант ограничение места либо тривиально, либо уже нормировано. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {K N : Type} [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
    [IsScalarTower k K N] {j : M →ₐ[k] N} {q : Place K N} {u : Label → N}
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed K] [CharZero K] [CharZero N]
    (m : Model l s z) (m' : Model (algebraMap k K l) (j s) u)

def TrivialOn (q : Place K N) (j : M →ₐ[k] N) : Prop :=
  ∀ x : M, x ≠ 0 → q.val (j x) = 1

omit [CharZero k] [IsAlgClosed K] [CharZero K] [CharZero N] in
theorem restriction_pair (h : CurveField k M) (hn : ¬TrivialOn q j) :
    ∃ w : Place k M, OverValuation w.val (q.val.comap j.toRingHom) := by
  have hc (a : k) : q.val (j (algebraMap k M a)) ≤ 1 := by
    rw [j.commutes,IsScalarTower.algebraMap_apply k K N]
    exact q.property.2 _
  have hs : ∃ x : M, x ≠ 0 ∧ q.val (j x) < 1 := by
    unfold TrivialOn at hn
    push Not at hn
    obtain ⟨x,hx,he⟩ := hn
    rcases he.lt_or_gt with hh | hh
    · exact ⟨x,hx,hh⟩
    exact ⟨x⁻¹,inv_ne_zero hx,by rw [map_inv₀,q.val.map_inv]; exact inv_lt_one_of_one_lt₀ hh⟩
  obtain ⟨x,hx,hs⟩ := hs
  have ht : Transcendental k x := by
    intro ha
    have hh : x ∈ algebraicClosure k M := mem_algebraicClosure_iff.mpr ha
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hh
    obtain ⟨a,rfl⟩ := mem_bot.mp hh
    have hi := hc a⁻¹
    rw [map_inv₀,map_inv₀,q.val.map_inv] at hi
    exact hs.not_ge ((inv_le_one₀ (lt_of_le_of_ne zero_le'
      (val_ne_zero q.val ((_root_.map_ne_zero j).mpr hx)).symm)).mp hi)
  obtain ⟨v,hv,ho,_⟩ := h.normalize_extension (w:=q.val.comap j.toRingHom) hc ht hs
  exact ⟨⟨v,hv⟩,ho⟩

omit [CharZero k] [CharZero M] [IsAlgClosed K] [CharZero K] [CharZero N] [IsAlgClosed k] in
theorem shift_image (j : M →ₐ[k] N) (a : k) (s : M) :
    j (algebraMap k M a - s) = algebraMap K N (algebraMap k K a) - j s := by
  rw [map_sub,j.commutes,IsScalarTower.algebraMap_apply k K N]

include m m' in
theorem same_index (ho : OverValuation w.val (q.val.comap j.toRingHom)) :
    ∃ x : M, x ≠ 0 ∧ placeOrder w.val x ≠ 0 ∧ placeOrder q.val (j x) = placeOrder w.val x := by
  rcases le_or_gt (w.val s) 1 with hw | hw
  · obtain ⟨a,ha⟩ := value_exists m.properties.1 hw
    have hh : Value q (j s) (algebraMap k K a) := by
      rw [← small_iff,← shift_image (K:=K) j a s]
      exact ho.small _ (small_iff.mpr ha)
    have hx : algebraMap k M a - s ≠ 0 := fun h =>
      m.trans ((sub_eq_zero.mp h) ▸ isAlgebraic_algebraMap (A:=M) a)
    refine ⟨_,hx,((order_pos _ hx).mpr (small_iff.mpr ha)).ne',?_⟩
    have hb : algebraMap k K (branch l) = branch (algebraMap k K l) := by simp [branch,map_ofNat]
    rw [shift_image (K:=K) j a s,m'.order_finite hh,m.order_finite ha,← hb,
      map_eq_zero_iff _ (algebraMap k K).injective,(algebraMap k K).injective.eq_iff]
  have hx : s ≠ 0 := fun he => m.trans (he.symm ▸ isAlgebraic_zero)
  have hq : 1 < q.val (j s) := lt_of_not_ge fun h => hw.not_ge (ho.reflect h)
  exact ⟨_,hx,(order_of_pole _ hw).ne,(m'.order_seven hq).trans (m.order_seven hw).symm⟩

include m m' in
theorem restrict_constants_place (q : Place K N) :
    TrivialOn q j ∨ ∃ w : Place k M, ∀ x, q.val (j x) = w.val x := by
  by_cases h : TrivialOn q j
  · exact .inl h
  obtain ⟨w,ho⟩ := restriction_pair m.properties.1 h
  obtain ⟨π,hn,hp⟩ := uniformizer_order w.property.1
  obtain ⟨x,hx,hx',he⟩ := same_index m m' ho
  have hi : placeOrder (q.val.comap j.toRingHom) π = 1 := by
    apply mul_right_cancel₀ hx'
    rw [one_mul,← order_scale ho.integral hn hp hx]
    exact he
  refine .inr ⟨w,fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy,map_zero,map_zero,map_zero]
  exact order_equal_val (v:=q.val.comap j.toRingHom) hy hy
    (by rw [order_scale ho.integral hn hp hy,hi,one_mul])

end Septic.Ninety
