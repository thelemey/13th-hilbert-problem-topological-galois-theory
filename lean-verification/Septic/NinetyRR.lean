import Septic.NinetyDetLayers

/-! Записка 52. Формула (1) в терминах минимальных скручиваний и критерий существования сечения. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable {B : Layers l s} {d : ι → ℤ} {j : ι}
variable [IsAlgClosed k] [CharZero k] [CharZero M] (m₀ : Model l s z)
variable {a₂ a₄ a₇ : ℤ} (F : Minimal B V d A) (hu : Uniform V) (hp : Profile B V a₂ a₄ a₇)

include m₀ F hu hp in
theorem Minimal.formula :
    2520 * (-(∑ i, d i)) =
      (Fintype.card ι : ℤ)*90 - (1260*a₂ + 630*a₄ + 360*a₇) := by
  have ht : Supported k B.support A.det :=
    fun v hv hn => Classical.byContradiction fun hh => hn (F.unramified m₀ hu hv hh)
  have he := m₀.properties.1.sum B.supported.valid ht
  have ha : Disjoint B.two B.four := disjoint_left.mpr fun _ hv hw =>
    m₀.parameter.branch_ne (B.two_mem.same B.four_mem hv hw)
  have hb : Disjoint (B.two ∪ B.four) B.seven := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have ht : v s ≤ 1 := (mem_union.mp hv).elim B.two_mem.integral B.four_mem.integral
    exact ((B.seven_mem v).mp hw).2.not_ge (order_nonneg _ ht)
  rw [Layers.support,sum_union hb,sum_union ha,
    sum_congr rfl (fun _ hv => F.two_det m₀ hu hp hv),
    sum_congr rfl (fun _ hv => F.four_det m₀ hu hp hv),
    sum_congr rfl (fun _ hv => F.seven_det m₀ hu hp hv)] at he
  simp only [sum_const,nsmul_eq_mul,B.two_card,B.four_card,B.seven_card] at he
  norm_num at he
  linarith

include m₀ hu hp in
theorem Frame.positive_euler (H : Frame B V d A)
    (hpos : 1260*a₂ + 630*a₄ + 360*a₇ < (Fintype.card ι : ℤ)*2610) :
    ∃ (d' : ι → ℤ) (A' : Matrix ι ι M) (j : ι),
      Minimal B V d' A' ∧ d' j = 0 := by
  obtain ⟨t,U,hU⟩ := H.minimize m₀.properties.1
  have he := hU.formula m₀ hu hp
  have hj : ∃ j, t j = 0 := by
    by_contra! h
    have hh : ∑ _i : ι, (1:ℤ) ≤ ∑ i, t i := by
      refine sum_le_sum fun i _ => ?_
      have := hU.1.nonneg m₀.properties.1 i
      have := h i
      omega
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
    linarith
  obtain ⟨j,hj⟩ := hj
  exact ⟨t,U,j,hU,hj⟩

include m₀ hu in
theorem Frame.ten (H : Frame B V d A) (hn : Fintype.card ι = 10) (ht : Profile B V 4 14 27) :
    ∃ x ∈ B.sections, x ≠ 0 := by
  obtain ⟨_,_,_,hm,hj⟩ := H.positive_euler m₀ hu ht (by rw [hn]; decide)
  exact hm.1.section hj

end Septic.Ninety
