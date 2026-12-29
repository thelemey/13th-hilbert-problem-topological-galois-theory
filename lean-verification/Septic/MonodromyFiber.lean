import Septic.MonodromyCommon
import Septic.MonodromyRestriction

/-! Записка 53. §11. Две независимые общие формы на общем слое заставляют все относительные совпадения подниматься до абсолютных. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {ω η : Ω[X⁄k]} {N : IntermediateField k X} {n : ℕ} {x : Fin n → X}
variable {t : M} {W : Submodule k (regularSpace d)}

theorem relative_pull (N : IntermediateField k X) (u : M →ₐ[k] X) (s a : M) :
    relative N (pull d u s a) = u (a / d s) • D N X (u s) := by
  change KaehlerDifferential.map k N X X (u (a / d s) • D k X (u s)) = _
  rw [map_smul,map_D]
  rfl

theorem fiber_ratio (N : IntermediateField k X) (s a : M) (hb : b ≠ 0) :
    relative N (pull d u s a) = u (a / b) • relative N (pull d u s b) := by
  rw [pull_ratio u d s a hb]
  exact (KaehlerDifferential.map k N X X).map_smul _ _

variable [CharZero k] [CharZero M] [CharZero X] [IsAlgClosed k]
    (h : CurveField k M) (hd : d s ≠ 0) (hn : D N X (v s) ≠ 0)

include h hd hn

omit [CharZero k] [CharZero X] in
theorem lift_fiber {ι : Type} {f : ι → M} (hi : LinearIndependent k f)
    (he : ∀ i, relative N (pull d u s (f i)) = relative N (pull d v s (f i)))
    {i j : ι} (hij : i ≠ j) (ha : relative N (pull d u s a) = relative N (pull d v s a)) :
    pull d u s a = pull d v s a := by
  let t := f i / f j
  have hb := hi.ne_zero j
  have hz : relative N (pull d v s (f j)) ≠ 0 := by
    rw [relative_pull]
    exact smul_ne_zero ((map_ne_zero_iff v v.injective).mpr (div_ne_zero hb hd)) hn
  have hm : u t = v t := by
    have hh := he i
    rw [fiber_ratio N s (f i) hb,fiber_ratio N s (f i) hb,he j] at hh
    exact smul_left_injective X hz hh
  have hd' : d ≠ 0 := fun hh => hd (by rw [hh];rfl)
  have ht := h.derivative_ne hd' (ratio_trans hi hij)
  have hv : D N X (v t) ≠ 0 := by
    intro hv
    apply hz
    rw [pull_change h v hd ht,relative_pull,show f i / f j = t from rfl,hv,smul_zero]
  rw [pull_change h u hd ht,pull_change h v hd ht] at ha ⊢
  change relative N (pull d u t a) = relative N (pull d v t a) at ha
  change pull d u t a = pull d v t a
  rw [relative_pull,relative_pull,hm] at ha
  rw [pull,pull,hm,smul_left_injective X hv ha]

theorem fiber_bound (hs : Transcendental k s) (hu : u ≠ v) (hg : 2 ≤ gapGenus k M) :
    let L := (relative N).comp (forms d u s - forms d v s)
    finrank k (LinearMap.ker L) ≤ (gapGenus k M + 1)/2 ∧
    gapGenus k M - (gapGenus k M + 1)/2 ≤ finrank k (LinearMap.range L) := by
  intro L
  have hd' : d ≠ 0 := fun hh => hd (by rw [hh];rfl)
  obtain ⟨_,hg'⟩ := h.regular_dimension hd'
  have hb := L.finrank_range_add_finrank_ker
  rw [hg'] at hb
  suffices finrank k (LinearMap.ker L) ≤ (gapGenus k M + 1)/2 by omega
  by_cases hh : finrank k (LinearMap.ker L) ≤ 1
  · omega
  let B := finBasis k (LinearMap.ker L)
  let f := (regularSpace d).subtype.comp (LinearMap.ker L).subtype
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hf := B.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hi)
  have he (w : LinearMap.ker L) :
      relative N (pull d u s (f w)) = relative N (pull d v s (f w)) := by
    rw [← sub_eq_zero,← map_sub]
    exact w.property
  have hl : LinearMap.ker L ≤ common d u v s := by
    intro w hw
    let i : Fin (finrank k (LinearMap.ker L)) := ⟨0,by omega⟩
    let j : Fin (finrank k (LinearMap.ker L)) := ⟨1,by omega⟩
    have hij : i ≠ j := fun ht => zero_ne_one (congrArg Fin.val ht)
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      (lift_fiber h hd hn hf (fun a => he (B a)) hij (he ⟨w,hw⟩)))
  exact (Submodule.finrank_mono hl).trans (common_bound h hs hd hu hg)

theorem fiber_136 (hs : Transcendental k s) (hu : u ≠ v) (hg : 136 ≤ gapGenus k M) :
    136 ≤ 2 * finrank k (LinearMap.range ((relative N).comp (forms d u s - forms d v s))) := by
  have hh := (fiber_bound h hd hn hs hu (by omega)).2
  omega

end Septic.Monodromy
