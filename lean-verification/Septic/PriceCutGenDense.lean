import Septic.PriceCutGenRay
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad

/-! Записка 58. §3. Плотность линейного пространства спуска по Зарискому. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
variable {G : Type} [Group G] {R : Rep n M G} {x y z a b : Vec n M} {g : G}
    {c : G → Fin n → Fin n → k} {L E : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000

open MvPolynomial
variable {W : Submodule k (Vec n M)} {p : MvPolynomial (Fin n) M}

theorem bind_eval {ι : Type} (b : ι → M) (u : Fin n → MvPolynomial ι M)
    (p : MvPolynomial (Fin n) M) :
    eval b (bind₁ u p) = eval (fun i => eval b (u i)) p :=
  eval₂Hom_bind₁ (RingHom.id _) _ _ _

theorem on_line [Infinite k] (hp : ∀ a ∈ W, eval a p = 0) (ha : a ∈ W) (hb : b ∈ W)
    (t : M) : eval (a + t • b) p = 0 := by
  let u (i : Fin n) : MvPolynomial Unit M := C (a i) + X () * C (b i)
  have he (v : Unit → M) : eval v (bind₁ u p) = eval (a + v () • b) p := by
    rw [bind_eval]
    simp only [u,map_add,eval_C,map_mul,eval_X]
    rfl
  have hh : bind₁ u p = 0 := by
    apply MvPolynomial.funext_set _ (fun _ => Set.infinite_range_of_injective
      (algebraMap k M).injective)
    intro v hv
    obtain ⟨r,hr⟩ := hv () (Set.mem_univ _)
    rw [he,map_zero,← hr]
    exact hp _ (W.add_mem ha (by rw [algebraMap_smul];exact W.smul_mem r hb))
  exact (he (fun _ => t)).symm.trans (by rw [hh,map_zero])

theorem translate [Infinite k] {x : Vec n M} (hx : x ∈ Submodule.span M (W : Set (Vec n M))) :
    ∀ p : MvPolynomial (Fin n) M, (∀ a ∈ W, eval a p = 0) →
      ∀ a ∈ W, eval (a + x) p = 0 := by
  induction hx using Submodule.closure_induction with
  | zero => intro p hp a ha; rw [add_zero];exact hp a ha
  | smul_mem t b hb => exact fun _ hp _ ha => on_line hp ha hb t
  | add x y _ _ hx hy =>
    intro p hp a ha
    let u (i : Fin n) : MvPolynomial (Fin n) M := X i + C (y i)
    have he (b : Vec n M) : eval b (bind₁ u p) = eval (b + y) p := by
      rw [bind_eval]
      simp only [u,map_add,eval_C,eval_X]
      rfl
    rw [← add_assoc,← he]
    exact hx _ (fun b hb => (he b).trans (hy p hp b hb)) a ha

theorem dense [Infinite k] (hs : Submodule.span M (W : Set (Vec n M)) = ⊤)
    (hp : p ≠ 0) : ∃ a ∈ W, eval a p ≠ 0 := by
  letI : Infinite M := Infinite.of_injective _ (algebraMap k M).injective
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro x
  have hx : x ∈ Submodule.span M (W : Set (Vec n M)) := by rw [hs];trivial
  simpa only [zero_add,map_zero] using translate hx p h 0 W.zero_mem

end CutGen

end Septic.Price
