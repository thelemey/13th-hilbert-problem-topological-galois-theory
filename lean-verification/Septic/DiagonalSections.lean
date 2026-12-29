import Septic.PicardFactor

/-! Записка 49, §7. Приведение отдельных сечений к одному множителю и устранение недиагонального блока. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]
    {B C : Type} [AddCommGroup B] [AddCommGroup C]

def Columns (b : C →+ B) (f : (i : ι) → C →+ A i) : Prop :=
  ∀ i, ∃ (g : A i →+ C) (d : ℕ), 0 < d ∧
    (∀ t, b (g t) = 0) ∧ (∀ t, f i (g t) = d • t) ∧
    ∀ k, k ≠ i → ∀ t, f k (g t) = 0

variable {b : C →+ B} {f : (i : ι) → C →+ A i} [Fintype ι]

theorem Columns.diagonal (h : Columns b f) :
    ∃ (s : ((i : ι) → A i) →+ C) (d : ℕ), 0 < d ∧
      (∀ t, b (s t) = 0) ∧ ∀ t i, f i (s t) = d • t i := by
  choose g n hn hb hf hg using h
  let m := fun i => ∏ k ∈ univ.erase i, n k
  let d := ∏ k, n k
  have hd (i) : m i * n i = d := prod_erase_mul _ _ (mem_univ i)
  let s : ((i : ι) → A i) →+ C :=
    { toFun := fun t => ∑ i, m i • g i (t i)
      map_zero' := by simp
      map_add' := by intros; simp only [Pi.add_apply,map_add,smul_add,sum_add_distrib] }
  refine ⟨s,d,prod_pos (fun i _ => hn i),?_,?_⟩
  · intro t
    change b (∑ i, m i • g i (t i)) = _
    simp [map_sum,hb]
  intro t i
  change f i (∑ k, m k • g k (t k)) = _
  rw [map_sum,sum_eq_single i]
  · rw [map_nsmul,hf,← mul_smul,hd]
  · intro k _ hki
    rw [map_nsmul,hg k i hki.symm,smul_zero]
  · simp

theorem Columns.factor (h : Columns b f) {l : B →+ C} {n : ℕ} (hn : 0 < n)
    (hl : ∀ t, b (l t) = n • t) :
    Factor (B × ((i : ι) → A i)) C := by
  obtain ⟨s,d,hd,hb,hf⟩ := h.diagonal
  let p : C →+ ((i : ι) → A i) :=
    { toFun := fun z i => f i z, map_zero' := by ext; simp, map_add' := by intros; ext; simp }
  let r : B →+ C := d • l - s.comp (p.comp l)
  refine ⟨d*n,mul_pos hd hn,r.coprod (n • s),b.prod p,?_⟩
  rintro ⟨z,t⟩
  apply Prod.ext
  · change b (d • l z - s (p (l z)) + n • s t) = (d*n) • z
    rw [map_add,map_sub,map_nsmul,hb,map_nsmul,hb,hl,mul_smul,smul_zero,sub_zero,add_zero]
  funext i
  change f i (d • l z - s (p (l z)) + n • s t) = (d*n) • t i
  rw [map_add,map_sub,map_nsmul,hf,map_nsmul,hf,show p (l z) i = f i (l z) from rfl,
    sub_self,zero_add,← mul_smul,mul_comm n d]

end Septic.Pic
