import Mathlib

namespace Proofs

/-- If `n^2` is even, then `n` is even. -/
theorem even_of_sq_even {n : ℤ} (h : Even (n^2)) : Even n := by
  have h' : n = n*(n + 1) - n^2 := by ring
  rw [h']
  exact Even.sub (Int.even_mul_succ_self n) (h)

end Proofs
