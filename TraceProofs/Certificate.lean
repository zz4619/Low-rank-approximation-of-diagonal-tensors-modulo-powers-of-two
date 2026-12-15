import TraceProofs.Data
import TraceProofs.Center

/-! The squared errors are integer numerators with denominator 2^(2d).
No conversion to floating point, external solver or native decision oracle is used. -/
namespace DyadicTrace.Example

def den : Nat := 2^3584
def modulus : Nat := 2^4096

def numerator (i j k : Nat) : Nat := scalar * coeff i * coeff j * coeff k

def target (i j k : Nat) : Nat := if i == j && j == k then den else 0

def sq (i j k : Nat) : Nat :=
  let s := Center.gap modulus (numerator i j k) (target i j k)
  s*s

theorem entry_realized (i j k : Nat) : ∃ g : Int,
    ((numerator i j k : Int) + (den : Int) * ((2 : Int)^512 * g) -
      (target i j k : Int))^2 = (sq i j k : Int) := by
  refine ⟨Center.correction modulus (numerator i j k) (target i j k), ?_⟩
  have ht : target i j k ≤ modulus := by unfold target; split <;> decide +kernel
  have he := Center.realize modulus (numerator i j k) (target i j k) (by decide +kernel) ht
  have heq : (den : Int) * ((2 : Int)^512) = (modulus : Int) := by decide +kernel
  rw [← Int.mul_assoc, heq, he]
  simp only [sq, Int.natCast_mul, Int.pow_succ, Int.pow_zero, Int.one_mul]

def errorSum (n : Nat) : Nat :=
  let r := List.range n
  (r.map fun i => (r.map fun j => (r.map fun k => sq i j k).sum).sum).sum

set_option maxHeartbeats 8000000

/-- A nonzero simple tensor, extended by zero on the eighth coordinate. -/
theorem witness_nonzero : 0 < numerator 0 0 0 ∧ coeff 7 = 0 := by
  decide +kernel

theorem block_error :
    14747233^2 * (7 * den^2) < 10^18 * errorSum 7 ∧
    10^18 * errorSum 7 < 14747234^2 * (7 * den^2) := by
  decide +kernel

theorem full_error :
    353822406^2 * (8 * den^2) < 10^18 * errorSum 8 ∧
    10^18 * errorSum 8 < 353822408^2 * (8 * den^2) := by
  decide +kernel

theorem omitted_label : errorSum 8 = errorSum 7 + den^2 := by
  decide +kernel

end DyadicTrace.Example
