import Septic.MarkedTriple
import Septic.TwoClusters

/-! Записка 45, §§7–8. Две карты в присутствии отмеченной метки.
Квадратный корень из множителя, равного единице с точностью до
(p-q)², заменяем рациональной поправкой к самой карте. -/
namespace Septic
variable {M : Type} [Field M] {p q β : M} {t z : Label → M}

def chartFactor (p q β t : M) := 1-(p-q)*β*(t-p)

def correctedChart (p q β : M) (t z : Label → M) (i : Label) :=
  q + ((t i-q)+z i*(t i-q))/(2 * chartFactor p q β (t i))

theorem corrected_graph [CharZero M] (hp : p-q ≠ 0) (hn : ∀ i, chartFactor p q β (t i) ≠ 0)
    (hz : ∀ i, z i ^ 2 * (t i-q) = (1+(p-q)^2*β)*(t i-p)) :
    ProjectivePair z (correctedChart p q β t z) := by
  refine ⟨q,-(p+q)/2,1,-1,?_,fun i => ?_⟩
  · convert div_ne_zero hp (two_ne_zero : (2:M) ≠ 0) using 1
    ring
  · unfold correctedChart
    have hh := hn i
    field_simp
    unfold chartFactor
    linear_combination hz i

theorem corrected_minus [CharZero M] (hp : p-q ≠ 0) (hn : ∀ i, chartFactor p q β (t i) ≠ 0)
    (hz : ∀ i, z i ^ 2 * (t i-q) = (1+(p-q)^2*β)*(t i-p)) :
    ProjectivePair z (correctedChart p q β t (fun i => -z i)) := by
  have he : ProjectivePair z (fun i => -z i) :=
    ⟨-1,0,0,1,by simp,fun i => by simp⟩
  exact he.trans (corrected_graph hp hn (by intro i;rw [neg_sq,hz]))

theorem joint_separation (A : Finset Label) (v : M) (ht : Function.Injective t)
    (i j : Label) (h : repeated A t v i = repeated A t v j)
    (h' : repeated Aᶜ t v i = repeated Aᶜ t v j) : i = j := by
  have he (k) : repeated A t v k + repeated Aᶜ t v k = t k+v := by
    by_cases hk : k ∈ A <;> simp [repeated,hk,add_comm]
  apply ht
  apply add_right_cancel (b := v)
  rw [← he,← he,h,h']

end Septic
