import Septic.SheetsPairs

/-! Записка 38, §8. Подгруппа перестановок, сохраняющих оба блока. -/
namespace Septic.Sheets
open Equiv Equiv.Perm

abbrev S := Perm Label

/-- Первая координата ядра второй проекции на чётной части. -/
def axis (K : Subgroup (S × S)) : Subgroup A7 where
  carrier := {a | (a.val,1) ∈ K}
  one_mem' := K.one_mem
  mul_mem' {x y} hx hy := by
    change (x.val,1) ∈ K at hx
    change (y.val,1) ∈ K at hy
    change (x.val*y.val,1) ∈ K
    simpa only [Prod.mk_mul_mk,one_mul] using K.mul_mem hx hy
  inv_mem' {x} hx := by
    change (x.val,1) ∈ K at hx
    change (x.val⁻¹,1) ∈ K
    have ht : (x.val⁻¹,(1 : S)⁻¹) ∈ K := K.inv_mem hx
    rwa [inv_one] at ht

variable {K : Subgroup (S × S)}

theorem axis_normal (hd : ∀ x : A7, (x.val,x.val) ∈ K) : (axis K).Normal := by
  constructor
  intro x hx a
  change (x.val,1) ∈ K at hx
  change (a.val*x.val*a.val⁻¹,1) ∈ K
  have ht : (a.val*x.val*a.val⁻¹,a.val*1*a.val⁻¹) ∈ K :=
    K.mul_mem (K.mul_mem (hd a) hx) (K.inv_mem (hd a))
  rwa [mul_one,mul_inv_cancel] at ht

/-- При тривиальном ядре нормализация диагонали следует из
сопряжения каждой её точки, без подсчёта порядка нормализатора. -/
theorem diagonal_of_axis_bot (hd : ∀ x : A7, (x.val,x.val) ∈ K)
    (ht : axis K = ⊥) {a b : S} (hab : (a,b) ∈ K) : a = b := by
  have hn : (alternatingGroup Label).Normal := inferInstance
  have hg : b⁻¹*a = 1 := by
    apply centralizer_A7
    intro g
    let x : A7 := ⟨_,hn.conj_mem _ g.property a⟩
    let y : A7 := ⟨_,hn.conj_mem _ g.property b⟩
    have hc : (x.val,y.val) ∈ K :=
      K.mul_mem (K.mul_mem hab (hd g)) (K.inv_mem hab)
    have hxy : x * y⁻¹ ∈ axis K := by
      change (x.val*y.val⁻¹,1) ∈ K
      have hm : (x.val*y.val⁻¹,y.val*y.val⁻¹) ∈ K := K.mul_mem hc (K.inv_mem (hd y))
      rwa [mul_inv_cancel] at hm
    rw [ht,Subgroup.mem_bot,mul_inv_eq_one] at hxy
    have he : a*g.val*a⁻¹ = b*g.val*b⁻¹ := congrArg Subtype.val hxy
    have he' : a*g.val = b*g.val*b⁻¹*a := mul_inv_eq_iff_eq_mul.mp he
    rw [mul_assoc,he',← mul_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc]
  exact (inv_mul_eq_one.mp hg).symm

theorem contains_product (hd : ∀ x : A7, (x.val,x.val) ∈ K)
    (hne : ∃ a b : S, (a,b) ∈ K ∧ a ≠ b) (x y : A7) :
    (x.val,y.val) ∈ K := by
  letI := simple_A7
  have ht := (axis_normal hd).eq_bot_or_eq_top.resolve_left (by
    obtain ⟨a,b,hab,hne⟩ := hne
    exact fun hb => hne (diagonal_of_axis_bot hd hb hab))
  have hxy : x * y⁻¹ ∈ axis K := by rw [ht]; exact Subgroup.mem_top _
  change (x.val*y.val⁻¹,1) ∈ K at hxy
  simpa only [Prod.mk_mul_mk,one_mul,inv_mul_cancel_right] using K.mul_mem hxy (hd y)

/-- Два варианта ядра заданы критерием принадлежности каждой пары. -/
theorem block_kernel (hd : ∀ x : A7, (x.val,x.val) ∈ K)
    (hne : ∃ a b : S, (a,b) ∈ K ∧ a ≠ b)
    (hp : ∀ a b : S, (a,b) ∈ K → sign a = sign b) :
    (∀ a b : S, (a,b) ∈ K ↔ sign a = 1 ∧ sign b = 1) ∨
    (∀ a b : S, (a,b) ∈ K ↔ sign a = sign b) := by
  have even (a b : S) (ha : sign a = 1) (hb : sign b = 1) : (a,b) ∈ K :=
    contains_product hd hne ⟨a,mem_alternatingGroup.mpr ha⟩ ⟨b,mem_alternatingGroup.mpr hb⟩
  by_cases h : ∀ a b : S, (a,b) ∈ K → sign a = 1
  · left
    intro a b
    exact ⟨fun hm => ⟨h a b hm,(hp a b hm).symm.trans (h a b hm)⟩,fun hm => even a b hm.1 hm.2⟩
  push_neg at h
  obtain ⟨u,v,huv,hu⟩ := h
  right
  intro a b
  refine ⟨hp a b,fun hab => ?_⟩
  by_cases ha : sign a = 1
  · exact even a b ha (hab.symm.trans ha)
  have he : sign a = sign u := ((Int.units_eq_one_or _).resolve_left ha).trans
    ((Int.units_eq_one_or _).resolve_left hu).symm
  have hf : sign b = sign v := hab.symm.trans (he.trans (hp u v huv))
  have hx := even (a*u⁻¹) (b*v⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
    (by rw [map_mul,map_inv,hf,mul_inv_cancel])
  simpa only [Prod.mk_mul_mk,inv_mul_cancel_right] using K.mul_mem hx huv

end Septic.Sheets

/-! Записка 38, §§7–8. На первом и втором блоках стоят одинаковые метки,
подобранные вдоль пар одной активной инволюции. -/
namespace Septic.Sheets
open Equiv Equiv.Perm

abbrev Letters := Label ⊕ Label

def exchange : Perm Letters := sumComm Label Label
def both (a b : S) : Perm Letters := Equiv.sumCongr a b

theorem exchange_sq : exchange * exchange = 1 := by
  apply Equiv.ext
  rintro (i|i) <;> rfl

theorem both_one : both 1 1 = 1 := by
  apply Equiv.ext
  rintro (i|i) <;> rfl

theorem both_mul (a b c d : S) : both a b * both c d = both (a*c) (b*d) := by
  apply Equiv.ext
  rintro (i|i) <;> rfl

theorem both_inv (a b : S) : (both a b)⁻¹ = both a⁻¹ b⁻¹ := by
  apply Equiv.ext
  rintro (i|i) <;> rfl

theorem exchange_mul (a b : S) : exchange * both a b = both b a * exchange := by
  apply Equiv.ext
  rintro (i|i) <;> rfl

theorem both_inj {a b c d : S} (h : both a b = both c d) : a = c ∧ b = d := by
  constructor
  · apply Equiv.ext
    intro i
    exact Sum.inl.inj (show (Sum.inl (a i) : Letters) = Sum.inl (c i) from
      Equiv.congr_fun h (Sum.inl i))
  apply Equiv.ext
  intro i
  exact Sum.inr.inj (show (Sum.inr (b i) : Letters) = Sum.inr (d i) from
    Equiv.congr_fun h (Sum.inr i))

theorem different {a b c d : S} : both a b ≠ both c d * exchange := by
  intro h
  have he : (Sum.inl (a 0) : Letters) = Sum.inr (d 0) := Equiv.congr_fun h (Sum.inl 0)
  contradiction

theorem switch_square (a b : S) :
    (both a b * exchange) * (both a b * exchange) = 1 ↔ b = a⁻¹ := by
  rw [mul_assoc,← mul_assoc exchange,exchange_mul,mul_assoc _ exchange,exchange_sq,
    mul_one,both_mul]
  constructor
  · intro h
    exact (eq_inv_of_mul_eq_one_right (both_inj (h.trans both_one.symm)).1)
  rintro rfl
  rw [mul_inv_cancel,inv_mul_cancel,both_one]

/-- Нетривиальные меридианы при выбранной разметке. -/
def switches : Set (Perm Letters) := {x | ∃ a b : S, x = both a b * exchange ∧ x*x = 1}

def form (R : S → S → Prop) (x : Perm Letters) : Prop :=
  ∃ a b : S, R a b ∧ (x = both a b ∨ x = both a b * exchange)

def sameSign (a b : S) : Prop := sign a = sign b

theorem parity {x : Perm Letters} (hx : x ∈ Subgroup.closure switches) :
    form sameSign x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a,b,rfl,h⟩ := hx
    obtain rfl := (switch_square a b).mp h
    refine ⟨a,a⁻¹,?_,Or.inr rfl⟩
    unfold sameSign
    rw [map_inv]
    exact (eq_inv_of_mul_eq_one_left (Int.units_mul_self _))
  | one => exact ⟨1,1,rfl,Or.inl both_one.symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,h,hx⟩ := hx
    obtain ⟨c,d,k,hy⟩ := hy
    unfold sameSign at h k
    have hu : sameSign (a*c) (b*d) := by unfold sameSign; rw [map_mul,map_mul,h,k]
    have hv : sameSign (a*d) (b*c) := by unfold sameSign; rw [map_mul,map_mul,h,k]
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact ⟨_,_,hu,Or.inl (both_mul ..)⟩
    · exact ⟨_,_,hu,Or.inr (by rw [← mul_assoc,both_mul])⟩
    · exact ⟨_,_,hv,Or.inr (by rw [mul_assoc,exchange_mul,← mul_assoc,both_mul])⟩
    · refine ⟨_,_,hv,Or.inl ?_⟩
      rw [mul_assoc,← mul_assoc exchange,exchange_mul,mul_assoc _ exchange,
        exchange_sq,mul_one,both_mul]
  | inv x _ hx =>
    obtain ⟨a,b,h,hx⟩ := hx
    unfold sameSign at h
    have hi : sameSign a⁻¹ b⁻¹ := by unfold sameSign; rw [map_inv,map_inv,h]
    rcases hx with rfl|rfl
    · exact ⟨_,_,hi,Or.inl (both_inv ..)⟩
    · refine ⟨b⁻¹,a⁻¹,Eq.symm hi,Or.inr ?_⟩
      have ht : exchange⁻¹ = exchange := (eq_inv_of_mul_eq_one_left exchange_sq).symm
      rw [mul_inv_rev,ht,both_inv,exchange_mul]

end Septic.Sheets

/-! Записка 38, предложение 4. Обе возможные группы на четырнадцати
листах описаны принадлежностью каждой перестановки. -/
namespace Septic.Sheets
open Equiv Equiv.Perm

def restrictBlocks (H : Subgroup (Perm Letters)) : Subgroup (S × S) :=
  H.comap ({
    toFun := fun x => both x.1 x.2
    map_one' := both_one
    map_mul' := fun x y => (both_mul x.1 x.2 y.1 y.2).symm
  } : S × S →* Perm Letters)

theorem exchange_iff (a b : S) : Commute (both a b) exchange ↔ a = b := by
  constructor
  · intro h
    exact (both_inj (mul_right_cancel (h.eq.trans (exchange_mul a b)))).1
  rintro rfl
  exact (exchange_mul a a).symm

variable {H : Subgroup (Perm Letters)}

theorem unpack (ht : exchange ∈ H) (hg : H ≤ Subgroup.closure switches)
    {x : Perm Letters} (hx : x ∈ H) :
    ∃ a b : S, (a,b) ∈ restrictBlocks H ∧ (x = both a b ∨ x = both a b * exchange) := by
  obtain ⟨a,b,_,h⟩ := parity (hg hx)
  refine ⟨a,b,?_,h⟩
  change both a b ∈ H
  rcases h with rfl|rfl
  · exact hx
  simpa only [mul_assoc,exchange_sq,mul_one] using H.mul_mem hx ht

/-- Центральность обмена противоречит неприводимости при наличии
ненулевого неподвижного вектора и хотя бы одного сдвинутого вектора. -/
theorem noncentral_of_fixed (ht : exchange ∈ H) {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] (ρ : H →* Module.End k V)
    (hirr : ∀ W : Submodule k V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hplus : ∃ v, v ≠ 0 ∧ ρ ⟨exchange,ht⟩ v = v)
    (hmove : ∃ w, ρ ⟨exchange,ht⟩ w ≠ w) :
    ∃ x ∈ H, ¬Commute x exchange := by
  by_contra! h
  let t : H := ⟨exchange,ht⟩
  let W := LinearMap.ker (ρ t - 1)
  have he (v : V) : v ∈ W ↔ ρ t v = v :=
    (LinearMap.mem_ker.trans sub_eq_zero)
  have hs (g : H) (v : V) (hv : v ∈ W) : ρ g v ∈ W := by
    have hc : t * g = g * t := Subtype.ext (h g.val g.property).eq.symm
    apply (he _).mpr
    change (ρ t * ρ g) v = ρ g v
    rw [← map_mul,hc,map_mul]
    change ρ g (ρ t v) = ρ g v
    rw [(he v).mp hv]
  rcases hirr W hs with hw|hw
  · obtain ⟨v,hv,hv'⟩ := hplus
    exact hv (by have hm := (he v).mpr hv'; rwa [hw,Submodule.mem_bot] at hm)
  obtain ⟨w,hw'⟩ := hmove
  exact hw' ((he _).mp (by rw [hw]; exact Submodule.mem_top))

theorem off_diagonal (ht : exchange ∈ H) (hg : H ≤ Subgroup.closure switches)
    (hn : ∃ x ∈ H, ¬Commute x exchange) :
    ∃ a b : S, (a,b) ∈ restrictBlocks H ∧ a ≠ b := by
  obtain ⟨x,hx,hn⟩ := hn
  obtain ⟨a,b,hm,h⟩ := unpack ht hg hx
  refine ⟨a,b,hm,fun he => hn ?_⟩
  have hc := (exchange_iff a b).mpr he
  rcases h with rfl|rfl
  · exact hc
  exact hc.mul_left (Commute.refl _)

/-- Коммутирование с обменом вынуждает одну перестановку на обоих блоках. -/
theorem diagonal (ht : exchange ∈ H) (hg : H ≤ Subgroup.closure switches)
    {x : Perm Letters} (hx : x ∈ H) (hc : Commute x exchange)
    {s : S} (ha : ∀ i, x (Sum.inl i) = Sum.inl (s i) ∨ x (Sum.inl i) = Sum.inr (s i)) :
    (s,s) ∈ restrictBlocks H := by
  obtain ⟨a,b,hm,h⟩ := unpack ht hg hx
  have he : a = b := by
    apply (exchange_iff a b).mp
    rcases h with rfl|rfl
    · exact hc
    have hu := hc.mul_left (Commute.refl exchange)
    rwa [mul_assoc,exchange_sq,mul_one] at hu
  subst b
  have hs : a = s := by
    apply Equiv.ext
    intro i
    rcases h with rfl|rfl
    · have hp : (Sum.inl (a i) : Letters) = Sum.inl (s i) ∨
          (Sum.inl (a i) : Letters) = Sum.inr (s i) := ha i
      exact Sum.inl.inj (hp.resolve_right (by simp))
    have hp : (Sum.inr (a i) : Letters) = Sum.inl (s i) ∨
        (Sum.inr (a i) : Letters) = Sum.inr (s i) := ha i
    exact Sum.inr.inj (hp.resolve_left (by simp))
  rwa [← hs]

theorem group_forms (ht : exchange ∈ H) (hg : H ≤ Subgroup.closure switches)
    (hn : ∃ x ∈ H, ¬Commute x exchange)
    (hd : ∀ a : A7, (a.val,a.val) ∈ restrictBlocks H) :
    (∀ x, x ∈ H ↔ form (fun a b => sign a = 1 ∧ sign b = 1) x) ∨
    (∀ x, x ∈ H ↔ form sameSign x) := by
  have hp (a b : S) (h : (a,b) ∈ restrictBlocks H) : sign a = sign b := by
    obtain ⟨c,d,hc,he⟩ := parity (hg (show both a b ∈ H from h))
    obtain ⟨rfl,rfl⟩ := both_inj (he.resolve_right different)
    exact hc
  have step (R : S → S → Prop) (h : ∀ a b, (a,b) ∈ restrictBlocks H ↔ R a b)
      (x : Perm Letters) : x ∈ H ↔ form R x := by
    constructor
    · intro hx
      obtain ⟨a,b,hm,he⟩ := unpack ht hg hx
      exact ⟨a,b,(h a b).mp hm,he⟩
    rintro ⟨a,b,hr,rfl|rfl⟩
    · exact (h a b).mpr hr
    exact H.mul_mem (show both a b ∈ H from (h a b).mpr hr) ht
  exact (block_kernel hd (off_diagonal ht hg hn) hp).imp
    (step (fun a b => sign a = 1 ∧ sign b = 1)) (step sameSign)

/-- Действие на парах задано только на левой букве каждой пары. -/
theorem classification {P : Type} [Group P]
    (ht : exchange ∈ H) (hg : H ≤ Subgroup.closure switches)
    (hn : ∃ x ∈ H, ¬Commute x exchange)
    (p : P →* Perm Letters) (hi : Function.Injective p) (hp : ∀ x, p x ∈ H)
    (hc : ∀ x, Commute (p x) exchange)
    (a : P →* S) (ha : ∀ x i, p x (Sum.inl i) = Sum.inl (a x i) ∨
      p x (Sum.inl i) = Sum.inr (a x i))
    (q : P →* A7) (hq : Function.Surjective q) :
    (∀ x, x ∈ H ↔ form (fun a b => sign a = 1 ∧ sign b = 1) x) ∨
    (∀ x, x ∈ H ↔ form sameSign x) := by
  have hk (x : P) (h : a x = 1) (u : Letters) :
      p x u = u ∨ p x u = exchange u := by
    have h' (i : Label) := ha x i
    simp only [h,one_apply] at h'
    rcases u with i|i
    · exact h' i
    have he : p x (Sum.inr i) = exchange (p x (Sum.inl i)) :=
      Equiv.congr_fun (hc x).eq (Sum.inl i)
    rcases h' i with hi|hi
    · exact Or.inl (by rw [he,hi]; rfl)
    exact Or.inr (by rw [he,hi])
  have he := (pairs exchange p hi hc a hk q hq).1
  apply group_forms ht hg hn
  intro s
  obtain ⟨x,hx⟩ := (show s.val ∈ a.range by rw [he]; exact s.property)
  rw [← hx]
  exact diagonal ht hg (hp x) (hc x) (ha x)

end Septic.Sheets
