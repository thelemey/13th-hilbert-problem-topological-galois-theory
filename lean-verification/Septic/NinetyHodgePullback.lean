import Septic.NinetyHodgeOperator
import Septic.NinetyHodgeConjugacy

/-! Записка 52. §4. Перестановки действуют на тензорах, чётные коммутируют со звездой, нечётные антикоммутируют. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

def pull (p : Perm Label) : Tensor k →ₗ[k] Tensor k where
  toFun f a b c := f (p a) (p b) (p c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {p : Perm Label} {u : k}

theorem Sends.pull_synth (h : Sends s p u) (x : Row → k) :
    pull p (synth s x) = synth u (x ᵥ* action s p) := by
  funext a b c
  change synth s x (p a) (p b) (p c) = _
  simp only [synth_apply,fun i => h i a b c,vecMul,dotProduct,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

variable [CharZero k]

theorem pull_side (hs : s^2 = -7) (p : Perm Label) {f : Tensor k}
    (h : f ∈ side s) : pull p f ∈ side (nextRoot p s) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,((stable_all p s hs).pull_synth x).symm⟩

omit [CharZero k] in
theorem pull_cube (p : Perm Label) {f : Tensor k} (h : f ∈ cube k) : pull p f ∈ cube k := by
  refine ⟨Alt.permute h.1 p,fun a b => ?_⟩
  exact (Equiv.sum_comp p (f (p a) (p b))).trans (h.2 _ _)

theorem signed (hs : s^2 = -7) (p : Perm Label) (f : cube k) :
    let g : cube k := ⟨pull p f.val,pull_cube p f.property⟩
    (unscaled hs g).val = (if sign p = 1 then (1:k) else -1) •
      pull p (unscaled hs f).val := by
  intro g
  let e := if sign p = 1 then (1:k) else -1
  have he (v : k) : e * v = nextRoot p v := by
    unfold e nextRoot
    split <;> simp
  have aux {v : k} (hv : v^2 = -7) {x : Tensor k} (hx : x ∈ side v) :
      IsStar (pull p x) (e • pull p (v • x)) := by
    rw [map_smul,smul_smul,he]
    exact star_side (next_sq hv _) (pull_side hv _ hx)
  obtain ⟨x,hx,y,hy,hxy⟩ := split_exists hs f.property
  have hh : (unscaled hs f).val = s • x + (-s) • y := by
    refine (unscaled_spec hs f).1.unique (unscaled hs f).property
      ((cube k).add_mem ((cube k).smul_mem _ (side_le _ hx))
        ((cube k).smul_mem _ (side_le _ hy))) ?_
    rw [← hxy]
    exact (star_side hs hx).add (star_side (opposite hs) hy)
  refine (unscaled_spec hs g).1.unique (unscaled hs g).property
    ((cube k).smul_mem e (pull_cube p (unscaled hs f).property)) ?_
  change IsStar (pull p f.val) (e • pull p (unscaled hs f).val)
  rw [hh,← hxy,map_add,map_add,smul_add]
  exact (aux hs hx).add (aux (opposite hs) hy)

theorem commutes (hs : s^2 = -7) (r : k) (p : A7) (f : cube k) :
    (normalized hs r ⟨pull p.val f.val,pull_cube p.val f.property⟩).val =
      pull p.val (normalized hs r f).val := by
  have hh := signed hs p.val f
  simp only [mem_alternatingGroup.mp p.property,if_true,one_smul] at hh
  change r⁻¹ • (unscaled hs ⟨pull p.val f.val,pull_cube p.val f.property⟩).val =
    pull p.val (r⁻¹ • (unscaled hs f).val)
  rw [hh,map_smul]

end Hodge

end Septic.Ninety
