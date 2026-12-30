import Septic.MotionsKeepPencil
import Septic.PlacesPencil

/-! Записка 61. §6. Остатки независимых параметров в полевом сечении Бертини. -/
namespace Septic.Motions
open IntermediateField Cardinal Places HasseWitt Torus
open scoped Classical IntermediateField
variable {F B k E : Type} [Field F] [Field B] [Field k] [Field E]
    [Algebra F B] [Algebra B E] [Algebra F E] [IsScalarTower F B E]
    [Algebra F k] [Algebra k E] [IsScalarTower F k E] {u : Fin 2 → k}
    {ι : Type} {v : ι → B} {f g : B} {V : ValuationSubring E}

theorem constant_map (hk : ConstantUnits k V) :
    ∃ r : k →+* Resid V, ∀ c, Reduces V (algebraMap k E c) (r c) := by
  have hm (c : k) : algebraMap k E c ∈ V := by
    by_cases h : c = 0
    · rw [h,map_zero]; exact V.zero_mem
    exact V.mem_of_valuation_le_one _ (hk c h).le
  let i := (algebraMap k E).codRestrict V.toSubring hm
  exact ⟨(IsLocalRing.residue V).comp i,fun c => ⟨i c,rfl,rfl⟩⟩

set_option maxHeartbeats 600000 in
theorem pencil_residue [CharZero B] [Algebra k (Resid V)]
    (hu : IsTranscendenceBasis F u) (hb : AlgebraicIndependent B (algebraMap k E ∘ u))
    (hi : AlgebraicIndependent F (Sum.elim ![f] v))
    (hk : ∀ c, Reduces V (algebraMap k E c) (algebraMap k (Resid V) c)) :
    let a := algebraMap k E (u 1)
    let M := B⟮a⟯
    ∀ j : M →+* Resid V, (∀ c, Reduces V (algebraMap M E c) (j c)) →
      Reduces V (algebraMap k E (u 0) - (algebraMap B E f + a * algebraMap B E g)) 0 →
      AlgebraicIndependent k (j ∘ algebraMap B M ∘ v) := by
  intro a M j hj ht
  let z := AdjoinSimple.gen B a
  letI : Algebra F (Resid V) := ((algebraMap k (Resid V)).comp (algebraMap F k)).toAlgebra
  letI : IsScalarTower F k (Resid V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F M E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc (c : F) : j (algebraMap F M c) = algebraMap F (Resid V) c := by
    apply (hj _).unique
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply F k E]
    exact hk (algebraMap F k c)
  let e : M →ₐ[F] Resid V := ⟨j,hc⟩
  have he : e z = algebraMap k (Resid V) (u 1) := (hj z).unique (hk (u 1))
  have hs : e (intercept z f g) = algebraMap k (Resid V) (u 0) := by
    have hh := ht.add (hj (intercept z f g))
    rw [intercept,map_add,map_mul] at hh
    change Reduces V (_ - (algebraMap B E f + a * algebraMap B E g) +
      (algebraMap B E f + a * algebraMap B E g)) (0 + _) at hh
    rw [sub_add_cancel,zero_add] at hh
    exact hh.unique (hk (u 0))
  exact keep_pencil (hb.transcendental 1) hi hu e he hs

end Septic.Motions
