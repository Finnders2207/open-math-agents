import Mathlib

namespace SparseHalfResearch

/-- The tail-column agreement estimate after deleting a perfect matching
from the four heavy signatures. The signed values x,y,z,w are the means
in cyclic order. The mass constraint follows from zero column mean. -/
theorem cycle_tail (h x y z w b : ℝ) (hh : 0 < h)
    (hb : b = 1/2 - 2*h)
    (hm : |h*(x+y+z+w)| ≤ 1-4*h) :
    b + h*(1+(x*y+y*z+z*w+w*x)/4) ≤ 1/(16*h) := by
  have hm' : (h*(x+y+z+w))^2 ≤ (1-4*h)^2 := by
    simpa only [sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg (h*(x+y+z+w))) hm 2)
  apply (le_div_iff₀ (by positivity : 0 < 16*h)).2
  rw [hb]
  nlinarith [sq_nonneg (h*((x+z)-(y+w)))]
#print axioms cycle_tail
end SparseHalfResearch
