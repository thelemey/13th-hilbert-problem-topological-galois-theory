import Septic.HamiltonPreimage
import Septic.RankTransport

/-! Записка 44, теорема 1 в общем расширении полей. Степень
трансцендентности поля дополнительных коэффициентов не ограничена. -/
namespace Septic
variable {k M N : Type} [Field k] [Field M] [Field N] {x t : Label → M}

theorem QuadMap.map (h : QuadMap t x) (j : M →+* N) : QuadMap (j ∘ t) (j ∘ x) := by
  obtain ⟨a,b,c,d,e,f,hn,he⟩ := h
  refine ⟨j a,j b,j c,j d,j e,j f,fun i => ?_,fun i => ?_⟩
  · have hh := (map_ne_zero_iff j j.injective).mpr (hn i)
    simpa only [map_add,map_mul,map_pow] using hh
  · simpa only [map_add,map_mul,map_pow] using congrArg j (he i)

variable [CharZero k] [CharZero M] [Algebra k M] {a b c : M}

theorem quadratic_bound (ht : Function.Injective t) (hx : Function.Injective x)
    (hh : Hamilton x) (hr : 3 ≤ crossRank k x) (h : QuadMap x t ∨ QuadMap t x) :
    2 ≤ crossRank k t := by
  let Ω := AlgebraicClosure M
  let j := IsScalarTower.toAlgHom k M Ω
  rw [← crossRank_map j t]
  rw [← crossRank_map j x] at hr
  rcases h with hu|hu
  · exact hamilton_preimage (j.injective.comp ht) (j.injective.comp hx)
      (hh.map j.toRingHom) hr (hu.map j.toRingHom)
  · exact hamilton_image (j.injective.comp ht) (j.injective.comp hx)
      (hh.map j.toRingHom) hr (hu.map j.toRingHom)

theorem septic_quadratic_extension [IsAlgClosed M] [Algebra k N]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (hm : Algebra.trdeg k M = 3) (j : M →ₐ[k] N)
    {u : Label → N} (hu : Function.Injective u)
    (h : QuadMap (j ∘ x) u ∨ QuadMap u (j ∘ x)) : 2 ≤ crossRank k u := by
  letI : CharZero N := residue_charZero j.toRingHom
  have hr : 3 ≤ crossRank k (j ∘ x) := by rw [crossRank_map,septic_crossRank hi hx hm]
  exact quadratic_bound hu (j.injective.comp hx.inj) ((septic_hamilton hx).map j.toRingHom) hr h

end Septic
