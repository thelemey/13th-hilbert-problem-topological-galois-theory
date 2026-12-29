import Septic.ClassConstructions

/-! Записка 49, §7. Сохранение явных построений при устранении перекрёстных членов. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]
    {B C : Type} [AddCommGroup B] [AddCommGroup C]

def BuiltColumns (F : Type) [Field F] (b : C →+ B) (f : (i : ι) → C →+ A i) : Prop :=
  ∀ i, ∃ (g : A i →+ C) (d : ℕ), Built F g ∧ 0 < d ∧
    (∀ t, b (g t) = 0) ∧ (∀ t, f i (g t) = d • t) ∧
    ∀ k, k ≠ i → ∀ t, f k (g t) = 0

variable {F : Type} [Field F] {b : C →+ B} {f : (i : ι) → C →+ A i} [Fintype ι]

theorem BuiltColumns.diagonal (h : BuiltColumns F b f) :
    ∃ (s : ((i : ι) → A i) →+ C) (d : ℕ), Built F s ∧ 0 < d ∧
      (∀ t, b (s t) = 0) ∧ ∀ t i, f i (s t) = d • t i := by
  choose g n hG hn hb hf hg using h
  let m := fun i => ∏ k ∈ univ.erase i, n k
  let d := ∏ k, n k
  have hd (i) : m i * n i = d := prod_erase_mul _ _ (mem_univ i)
  let e (i : ι) : ((j : ι) → A j) →+ A i :=
    { toFun := fun t => t i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let s := ∑ i, m i • (g i).comp (e i)
  have he (t) : s t = ∑ i, m i • g i (t i) := by
    let ev : (((i : ι) → A i) →+ C) →+ C :=
      { toFun := fun f => f t, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev (∑ i, m i • (g i).comp (e i)) = _
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_nsmul]
    rfl
  refine ⟨s,d,?_,prod_pos (fun i _ => hn i),?_,?_⟩
  · exact Built.sum univ (fun i => ((hG i).comp (.projection i (e i) (fun _ => rfl))).scale (m i))
  · intro t
    rw [he]
    simp [map_sum,hb]
  intro t i
  rw [he,map_sum,sum_eq_single i]
  · rw [map_nsmul,hf,← mul_smul,hd]
  · intro k _ hki
    rw [map_nsmul,hg k i hki.symm,smul_zero]
  · simp

theorem BuiltColumns.factor (h : BuiltColumns F b f) {l : B →+ C} {n : ℕ} (hn : 0 < n)
    (hl : ∀ t, b (l t) = n • t)
    (hb' : Built F b) (hl' : Built F l) (hf' : ∀ i, Built F (f i)) :
    BuiltFactor F (B × ((i : ι) → A i)) C := by
  obtain ⟨s,d,hs,hd,hb,hf⟩ := h.diagonal
  let p : C →+ ((i : ι) → A i) :=
    { toFun := fun z i => f i z, map_zero' := by ext; simp, map_add' := by intros; ext; simp }
  let r : B →+ C := d • l - s.comp (p.comp l)
  have hp : Built F p := .tuple hf' (fun _ _ => rfl)
  have hr : Built F r := (hl'.scale d).sub (hs.comp (hp.comp hl'))
  refine ⟨d*n,mul_pos hd hn,r.coprod (n • s),b.prod p,
    hr.coprod (hs.scale n),hb'.prod hp,?_⟩
  rintro ⟨z,t⟩
  apply Prod.ext
  · change b (d • l z - s (p (l z)) + n • s t) = (d*n) • z
    rw [map_add,map_sub,map_nsmul,hb,map_nsmul,hb,hl,mul_smul,smul_zero,sub_zero,add_zero]
  funext i
  change f i (d • l z - s (p (l z)) + n • s t) = (d*n) • t i
  rw [map_add,map_sub,map_nsmul,hf,map_nsmul,hf,show p (l z) i = f i (l z) from rfl,
    sub_self,zero_add,← mul_smul,mul_comm n d]

end Septic.Pic
