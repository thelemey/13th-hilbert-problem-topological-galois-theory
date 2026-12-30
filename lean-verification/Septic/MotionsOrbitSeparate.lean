import Septic.MotionsOrbitHyperplane

/-! Записка 61. §6. Орбитальные формы разделяют в точности аффинные классы с точностью до действия группы. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]

def SameOrbit (G : Subgroup (Equiv.Perm (Fin n))) (x y : Fin n → M) : Prop :=
  ∃ (g : G) (a b : M), a ≠ 0 ∧ ∀ l, y (g.val l) = a*x l+b

theorem same_of_test [Infinite M] (hx : Varies x) (hy : Varies y)
    (h : ∀ v, orbitForm G i x v = 0 → orbitForm G i y v = 0) : SameOrbit G x y := by
  obtain ⟨j,hj⟩ := hx.move 1 i
  have hn : x j-x i ≠ 0 := sub_ne_zero.mpr hj
  obtain ⟨g,hg⟩ := common_factor h j
  have hm : y (g.val j)-y (g.val i) ≠ 0 := by
    intro he
    obtain ⟨l,hl⟩ := hy.move g.val i
    have hh := hg l
    rw [he,mul_zero] at hh
    exact mul_ne_zero hn (sub_ne_zero.mpr hl) hh
  let a := (y (g.val j)-y (g.val i))/(x j-x i)
  refine ⟨g,a,y (g.val i)-a*x i,div_ne_zero hm hn,fun l => ?_⟩
  have he : y (g.val l)-y (g.val i) = a*(x l-x i) := by
    unfold a
    rw [div_mul_eq_mul_div,eq_div_iff hn,mul_comm, hg,mul_comm]
  linear_combination he

theorem orbit_separate [Infinite k] [Infinite M] (hx : Varies x) (hy : Varies y) :
    (∃ c : M, c ≠ 0 ∧ ∀ v : Fin n → k, orbitForm G i y (algebraMap k M ∘ v) =
      c * orbitForm G i x (algebraMap k M ∘ v)) ↔ SameOrbit G x y := by
  constructor
  · rintro ⟨c,_,hc⟩
    have he : orbitDual G i y = C c * orbitDual G i x := by
      apply MvPolynomial.funext_set _
        (fun _ => Set.infinite_range_of_injective (algebraMap k M).injective)
      intro w hw
      obtain ⟨v,rfl⟩ := Set.range_piMap _ ▸ hw
      rw [eval_orbit_dual,map_mul,eval_C,eval_orbit_dual]
      exact hc v
    apply same_of_test (G:=G) (i:=i) hx hy
    intro v hv
    rw [← eval_orbit_dual,he,map_mul,eval_orbit_dual,hv,mul_zero]
  rintro ⟨g,a,b,ha,hg⟩
  refine ⟨a ^ Fintype.card G,pow_ne_zero _ ha,fun v => ?_⟩
  rw [← orbit_invariant G i y _ g,show y ∘ g.val = fun l => a*x l+b from funext hg,orbit_affine]

end Septic.Motions
