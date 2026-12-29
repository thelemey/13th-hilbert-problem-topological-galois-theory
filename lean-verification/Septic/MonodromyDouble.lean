import Septic.SevenRelations
import Septic.GenusForms
import Septic.Triples
import Septic.MonodromyOperator

/-! Записка 53. Усреднение по стабилизатору одной координаты при двойной транзитивности. -/
namespace Septic.Monodromy
open Finset MulAction Module
open scoped Classical
variable {k Γ ι V W : Type} [Field k] [Group Γ] [Fintype Γ] [Fintype ι]
    [MulAction Γ ι] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] V)

noncomputable def pairSum (i : ι) (g : Γ) (x : ι) : W →ₗ[k] V :=
  ∑ r : stabilizer Γ i, A (g • (r.val • x))

omit [Fintype ι] in
theorem pair_diag (i : ι) (g : Γ) (w : W) :
    pairSum A i g i w = Fintype.card (stabilizer Γ i) • A (g • i) w := by
  have he (r : stabilizer Γ i) : r.val • i = i := r.property
  rw [pairSum,LinearMap.sum_apply]
  simp only [he,sum_const,card_univ]

omit [Fintype ι] in
theorem pair_off (ht : IsMultiplyPretransitive Γ ι 2) {i x y : ι} (g : Γ)
    (hx : i ≠ x) (hy : i ≠ y) : pairSum A i g x = pairSum A i g y := by
  obtain ⟨r,hr,hr'⟩ := is_two_pretransitive_iff.mp ht hy hx
  let t : stabilizer Γ i := ⟨r,hr⟩
  have hh (a : stabilizer Γ i) :
      A (g • (a.val • x)) = A (g • ((a*t).val • y)) := by
    rw [Subgroup.coe_mul,mul_smul,show t.val • y = x from hr']
  unfold pairSum
  rw [sum_congr rfl (fun a _ => hh a)]
  exact Equiv.sum_comp (Equiv.mulRight t) (fun a : stabilizer Γ i => A (g • (a.val • y)))

theorem pair_total (i : ι) (g : Γ) (w : W) :
    (∑ x, pairSum A i g x w) =
      Fintype.card (stabilizer Γ i) • ∑ x, A x w := by
  simp only [pairSum,LinearMap.sum_apply]
  rw [sum_comm]
  have he (r : stabilizer Γ i) : (∑ x, A (g • (r.val • x)) w) = ∑ x, A x w := by
    exact Equiv.sum_comp ((MulAction.toPerm r.val).trans (MulAction.toPerm g)) (fun x => A x w)
  rw [sum_congr rfl (fun r _ => he r),sum_const,card_univ]

end Septic.Monodromy

/-! Записка 53. Соотношение с нулевой суммой коэффициентов заставляет совпасть образы каждого коэффициента. -/
namespace Septic.Monodromy
open Finset MulAction Module
open scoped Classical
variable {k Γ ι V W : Type} [Field k] [Group Γ] [Fintype Γ] [Fintype ι]
    [MulAction Γ ι] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] V)

variable {w : ι → W}
    (ht : IsMultiplyPretransitive Γ ι 2)
    (hw : ∑ i, w i = 0)
    (he : ∀ g : Γ, ∑ i, A (g • i) (w i) = 0)
include ht hw he

theorem pair_equal (g : Γ) (i x : ι) :
    pairSum A i g x (w i) = pairSum A i g i (w i) := by
  by_cases hx : i = x
  · rw [hx]
  have ha : (∑ j, pairSum A i g j (w j)) = 0 := by
    simp only [pairSum,LinearMap.sum_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    simpa only [mul_smul] using he (g*r.val)
  have hb : (∑ j, pairSum A i g x (w j)) = 0 := by rw [← map_sum,hw,map_zero]
  have hd : (∑ j, (pairSum A i g x (w j) - pairSum A i g j (w j))) = 0 := by
    rw [sum_sub_distrib,ha,hb,sub_zero]
  rw [sum_eq_single i] at hd
  · exact sub_eq_zero.mp hd
  · intro j _ hj
    rw [pair_off A ht g hx (Ne.symm hj),sub_self]
  · simp

theorem pair_forced [CharZero k] (i : ι) (g : Γ) : A (g • i) (w i) = A i (w i) := by
  have hh (t : Γ) : Fintype.card ι •
      (Fintype.card (stabilizer Γ i) • A (t • i) (w i)) =
      Fintype.card (stabilizer Γ i) • ∑ j, A j (w i) := by
    have H := pair_total A i t (w i)
    rw [sum_congr rfl (fun x _ => pair_equal A ht hw he t i x),
      sum_const,card_univ,pair_diag] at H
    exact H
  have hl := (hh g).trans (hh 1).symm
  rw [one_smul] at hl
  have hc {n : ℕ} (hn : 0 < n) {a b : V} (hab : n • a = n • b) : a = b := by
    rw [← Nat.cast_smul_eq_nsmul k,← Nat.cast_smul_eq_nsmul k] at hab
    exact smul_right_injective V (by exact_mod_cast hn.ne' : (n:k) ≠ 0) hab
  letI : Nonempty ι := ⟨i⟩
  exact hc Fintype.card_pos (hc Fintype.card_pos hl)

theorem augmentation_injective [CharZero k] [Nontrivial ι]
    (hs : ∀ i j, i ≠ j → ∀ z, A i z = A j z → z = 0) : w = 0 := by
  funext i
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨g,hg,_⟩ := is_two_pretransitive_iff.mp ht hj.symm hj
  have hh := pair_forced A ht hw he i g
  rw [hg] at hh
  exact hs j i hj _ hh

end Septic.Monodromy

/-! Записка 53. Ранг разности на перестановочном модуле с коэффициентами. В числе циклов учтены неподвижные точки. -/
namespace Septic.Monodromy
open Finset Module Equiv Equiv.Perm
open scoped Classical
variable {k ι W : Type} [Field k] [Fintype ι] [AddCommGroup W] [Module k W]

abbrev Cycles (p : Perm ι) := Quotient (SameCycle.setoid p)

noncomputable def cycleDiff (k W : Type) [Field k] [AddCommGroup W] [Module k W]
    (p : Perm ι) : (ι → W) →ₗ[k] (ι → W) where
  toFun w i := w (p i) - w i
  map_add' x y := by funext i;simp only [Pi.add_apply];abel
  map_smul' c w := by funext i;simp only [Pi.smul_apply,RingHom.id_apply,smul_sub]

omit [AddCommGroup W] in
theorem constant_cycle {p : Perm ι} {w : ι → W} (hw : ∀ i, w (p i) = w i)
    {i j : ι} (h : SameCycle p i j) : w i = w j := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,hw,← ih]

theorem cycle_kernel [FiniteDimensional k W] (p : Perm ι) :
    finrank k (LinearMap.ker (cycleDiff k W p)) = Nat.card (Cycles p) * finrank k W := by
  letI : Fintype (Cycles p) := Fintype.ofFinite _
  let q : ι → Cycles p := Quotient.mk _
  have he (i : ι) : q (p i) = q i := by
    symm
    exact Quotient.sound (show SameCycle p i (p i) from ⟨1,by rw [zpow_one]⟩)
  let L : (Cycles p → W) →ₗ[k] LinearMap.ker (cycleDiff k W p) :=
    { toFun := fun f => ⟨f ∘ q,LinearMap.mem_ker.mpr (funext fun i =>
        sub_eq_zero.mpr (congrArg f (he i)))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    intro f g h
    funext x
    obtain ⟨i,rfl⟩ := Quotient.exists_rep x
    exact congrFun (congrArg (fun z : LinearMap.ker (cycleDiff k W p) => z.val) h) i
  have hs : Function.Surjective L := by
    intro w
    have hw (i) : w.val (p i) = w.val i :=
      sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp w.property) i)
    exact ⟨Quotient.lift w.val (fun _ _ h => constant_cycle hw h),rfl⟩
  rw [← (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq,finrank_pi_fintype]
  simp [Nat.card_eq_fintype_card]

theorem cycle_rank [FiniteDimensional k W] (p : Perm ι) :
    finrank k (LinearMap.range (cycleDiff k W p)) =
      (Fintype.card ι - Nat.card (Cycles p)) * finrank k W := by
  have he := (cycleDiff k W p).finrank_range_add_finrank_ker
  rw [cycle_kernel,finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] at he
  rw [Nat.sub_mul]
  omega

end Septic.Monodromy

/-! Записка 53. Гиперплоскость суммы нуль с векторными коэффициентами. Инъекция в целевое представление. -/
namespace Septic.Monodromy
open Finset MulAction Module
open scoped Classical
variable {k Γ ι V W : Type} [Field k] [Group Γ] [Fintype Γ] [Fintype ι]
    [MulAction Γ ι] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] V)

noncomputable def total (k ι W : Type) [Field k] [Fintype ι] [AddCommGroup W]
    [Module k W] : (ι → W) →ₗ[k] W where
  toFun w := ∑ i, w i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum]

noncomputable abbrev aug (k ι W : Type) [Field k] [Fintype ι] [AddCommGroup W]
    [Module k W] := LinearMap.ker (total k ι W)

theorem aug_rank [Nonempty ι] [FiniteDimensional k W] :
    finrank k (aug k ι W) = (Fintype.card ι - 1) * finrank k W := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hs : Function.Surjective (total k ι W) := by
    intro w
    refine ⟨fun j => if i = j then w else 0,?_⟩
    simp [total]
  have he := (total k ι W).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi_fintype,sum_const,card_univ,
    smul_eq_mul] at he
  rw [Nat.sub_mul,one_mul]
  unfold aug
  omega

noncomputable def combine : (ι → W) →ₗ[k] V where
  toFun w := ∑ i, A i (w i)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum]

variable (T : Γ →* (V ≃ₗ[k] V)) (ha : ∀ g i w, T g (A i w) = A (g • i) w)
include ha

omit [Fintype Γ] in
theorem combine_equivariant (g : Γ) (w : ι → W) :
    T g (combine A w) = combine A (fun x => w (g⁻¹ • x)) := by
  change T g (∑ i, A i (w i)) = ∑ x, A x (w (g⁻¹ • x))
  rw [map_sum]
  simpa only [MulAction.toPerm_apply,inv_smul_smul,ha] using
    Equiv.sum_comp (MulAction.toPerm g) (fun x => A x (w (g⁻¹ • x)))

theorem combine_injective [CharZero k] [Nontrivial ι] (ht : IsMultiplyPretransitive Γ ι 2)
    (hs : ∀ i j, i ≠ j → ∀ z, A i z = A j z → z = 0) :
    Function.Injective ((combine A).domRestrict (aug k ι W)) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro w hw
  refine Subtype.ext (augmentation_injective A ht (w:=w.val) w.property ?_ hs)
  intro g
  have he : T g (∑ i, A i (w.val i)) = 0 := (congrArg (T g)
    (show combine A w.val = 0 from hw)).trans (map_zero _)
  simpa only [map_sum,ha] using he

end Septic.Monodromy

/-! Записка 53. Теорема 6 для дважды транзитивного действия и совместимой системы линейных отображений. -/
namespace Septic.Monodromy
open Finset MulAction Module
open scoped Classical
variable {k Γ ι V W : Type} [Field k] [Group Γ] [Fintype Γ] [Fintype ι]
    [MulAction Γ ι] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] V)

variable [CharZero k] [Nontrivial ι] [FiniteDimensional k V] [FiniteDimensional k W]
    (T : Γ →* (V ≃ₗ[k] V)) (ha : ∀ g i w, T g (A i w) = A (g • i) w)
    (ht : IsMultiplyPretransitive Γ ι 2)
    (hs : ∀ i j, i ≠ j → ∀ z, A i z = A j z → z = 0)
include ha ht hs

theorem dimension_double : (Fintype.card ι - 1) * finrank k W ≤ finrank k V := by
  rw [← aug_rank]
  exact LinearMap.finrank_le_finrank_of_injective (combine_injective A T ha ht hs)

theorem defect_double (g : Γ) :
    (Fintype.card ι - Nat.card (Cycles (MulAction.toPerm g : Equiv.Perm ι))) * finrank k W ≤ defect T g := by
  let p : Equiv.Perm ι := MulAction.toPerm g
  let R := LinearMap.range (cycleDiff k W p)
  have he : R ≤ aug k ι W := by
    rintro _ ⟨w,rfl⟩
    change (∑ i, (w (p i) - w i)) = 0
    rw [sum_sub_distrib,Equiv.sum_comp p w,sub_self]
  let L := (combine A).comp R.subtype
  have hi : Function.Injective L := by
    intro x y heq
    have hh := combine_injective A T ha ht hs
      (a₁:=(⟨x.val,he x.property⟩ : aug k ι W))
      (a₂:=(⟨y.val,he y.property⟩ : aug k ι W)) heq
    exact Subtype.ext (congrArg (fun z : aug k ι W => z.val) hh)
  have hm (x : R) : L x ∈ LinearMap.range (changeMap T g) := by
    obtain ⟨w,hw⟩ := x.property
    let y := fun i => w (g • i)
    have hh : T g (combine A y) = combine A w := by
      rw [combine_equivariant A T ha]
      simp only [y,smul_inv_smul]
    refine ⟨-combine A y,?_⟩
    change T g (-combine A y) - -combine A y = combine A x.val
    rw [← hw,map_neg,hh,show cycleDiff k W p w = y-w from rfl,map_sub]
    abel
  rw [← cycle_rank]
  exact LinearMap.finrank_le_finrank_of_injective
    (f:=L.codRestrict _ hm) (fun _ _ h => hi (congrArg Subtype.val h))

theorem double_272 (hw : 272 ≤ finrank k W) (g : Γ) :
    272 * (Fintype.card ι - 1) ≤ finrank k V ∧
    272 * (Fintype.card ι - Nat.card (Cycles (MulAction.toPerm g : Equiv.Perm ι))) ≤ defect T g := by
  rw [mul_comm,mul_comm 272]
  exact ⟨(Nat.mul_le_mul_left _ hw).trans (dimension_double A T ha ht hs),
    (Nat.mul_le_mul_left _ hw).trans (defect_double A T ha ht hs g)⟩

end Septic.Monodromy
