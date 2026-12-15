import Std

/-! An even root of the polynomial in (3.1) lifts to every power of two. We use finite differences, without polynomial libraries. -/
namespace DyadicTrace.Lift

def cheb (x : Int) : Nat → Int
  | 0 => 2
  | 1 => x
  | j+2 => x * cheb x (j+1) - cheb x j

def parity (j : Nat) : Int := if j%2 = 0 then 0 else 1

def poly (k : Nat) (x : Int) : Int :=
  15 * cheb x k + (if k%2 = 0 then 3 else 0) * x + 2

/-- At an even input C_j is even. Its difference over an even step
is that step times an integer of the same parity as j. -/
theorem cheb_step (r s : Int) (j : Nat) :
    ∃ a b : Int, cheb (2*r) j = 2*a ∧
      cheb (2*(r+s)) j = 2*a + 2*s*(parity j + 2*b) := by
  match j with
  | 0 => exact ⟨1, 0, by simp [cheb, parity]⟩
  | 1 => exact ⟨r, 0, by simp [cheb, parity, Int.mul_add]⟩
  | t+2 =>
    obtain ⟨a,b,ha,hb⟩ := cheb_step r s t
    obtain ⟨c,d,hc,hd⟩ := cheb_step r s (t+1)
    have hpar : parity (t+2) = parity t := by unfold parity; split <;> split <;> omega
    refine ⟨2*r*c-a, c+(r+s)*(parity (t+1)+2*d)-parity t-b, ?_, ?_⟩
    · rw [cheb, ha, hc]
      grind
    · rw [cheb, hb, hd, hpar]
      grind

theorem odd_step (k : Nat) (r s : Int) :
    ∃ b : Int, poly k (2*(r+s)) = poly k (2*r) + 2*s*(2*b+1) := by
  obtain ⟨a, u, ha, hu⟩ := cheb_step r s k
  unfold poly
  rw [ha, hu]
  unfold parity
  by_cases hk : k%2 = 0
  · simp only [ite_eq_left hk]
    exact ⟨15*u+1, by grind⟩
  · simp only [ite_eq_right hk]
    exact ⟨15*u+7, by grind⟩

/-- Every positive exponent is j+1. The modular root is 2*r. -/
theorem lifted_root (k j : Nat) :
    ∃ r a : Int, poly k (2*r) = 2^(j+1)*a := by
  induction j with
  | zero =>
    obtain ⟨a, _, ha, _⟩ := cheb_step 0 0 k
    refine ⟨0, 15*a+1, ?_⟩
    unfold poly
    rw [ha]
    grind
  | succ j ih =>
    obtain ⟨r,a,ha⟩ := ih
    have h : (∃ t : Int, a=2*t) ∨ (∃ t : Int, a=2*t+1) := by
      by_cases he : a%2=0
      · exact .inl ⟨a/2, by omega⟩
      · exact .inr ⟨a/2, by omega⟩
    rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨r,t,?_⟩
      rw [ha, ht, Int.pow_succ _ (j+1)]
      grind
    · obtain ⟨b,hb⟩ := odd_step k r (2^j)
      refine ⟨r+2^j, t+b+1, ?_⟩
      rw [hb, ha, ht, Int.pow_succ _ (j+1), Int.pow_succ _ j]
      grind

end DyadicTrace.Lift
