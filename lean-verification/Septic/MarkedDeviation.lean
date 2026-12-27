import Septic.SignOrder

/-! Записка 45, §5. Для нормировки выбираем одну неотмеченную
метку j с координатой w. Квадратный корень из общего множителя s
в поле функций не нужен. -/
namespace Septic
variable {M : Type} [Field M] {p q s j w a b c x y z : M}

def midTerm (p q a : M) := 2*a-p-q

def deviation (p q j w a x : M) := midTerm p q j*x - w*midTerm p q a

def errorFactor (p q s j a : M) := s*(a-j)*(a+j-p-q)

theorem deviation_product (hw : w^2 = s*((j-p)*(j-q))) (hx : x^2 = s*((a-p)*(a-q))) :
    deviation p q j w a x * deviation p q j (-w) a x =
      (p-q)^2 * errorFactor p q s j a := by
  have he : deviation p q j w a x * deviation p q j (-w) a x =
      (midTerm p q j)^2*x^2 - w^2*(midTerm p q a)^2 := by
    unfold deviation
    ring
  rw [he,hw,hx]
  unfold midTerm errorFactor
  ring

theorem deviation_ratio (hw : w^2 = s*((j-p)*(j-q))) (hx : x^2 = s*((a-p)*(a-q)))
    (hy : y^2 = s*((b-p)*(b-q))) (ha : deviation p q j w a x ≠ 0)
    (hb : deviation p q j (-w) b y ≠ 0) (hn : errorFactor p q s j a ≠ 0) :
    deviation p q j w b y / deviation p q j w a x =
      (errorFactor p q s j b * deviation p q j (-w) a x) /
      (errorFactor p q s j a * deviation p q j (-w) b y) := by
  apply (div_eq_div_iff ha (mul_ne_zero hn hb)).mpr
  linear_combination errorFactor p q s j a * deviation_product hw hy -
    errorFactor p q s j b * deviation_product hw hx

theorem deviation_det (p q j w a b c x y z : M) :
    midTerm p q j * signDet a b c x y z =
      signDet a b c (deviation p q j w a x) (deviation p q j w b y)
        (deviation p q j w c z) := by
  unfold signDet deviation midTerm
  ring

end Septic
