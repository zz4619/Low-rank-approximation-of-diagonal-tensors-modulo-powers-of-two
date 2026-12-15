import Std

namespace DyadicTrace

/-- If a minor expansion uses at most r rows from the dyadic matrix
and at most a rows from the integral residual matrix, this is its budget. -/
theorem minorBudget {s a r j k : Nat} (hj : j ≤ a) (hk : k ≤ r)
    (h : j+k ≤ s) (d q : Nat) :
    q*s + d*k ≤ q*(s-j-k) + q*a + (q+d)*r := by
  have h₁ := Nat.mul_le_mul_left q hj
  have h₂ := Nat.mul_le_mul_left (q+d) hk
  have h₃ : q*s = q*(s-j-k) + q*k + q*j := by
    rw [← Nat.mul_add, ← Nat.mul_add, show s-j-k+k+j=s by omega]
  rw [Nat.add_mul] at h₂
  omega

end DyadicTrace
