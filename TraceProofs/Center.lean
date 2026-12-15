import Std

/-! Convert an exact distance to the modular lattice into an integer
coefficient for the divisible summand. Both input numerators are natural. -/
namespace DyadicTrace.Center

def gap (M x y : Nat) : Nat :=
  let u := (x + M - y) % M
  min u (M-u)

def correction (M x y : Nat) : Int :=
  let u := (x + M - y) % M
  let t : Int := ((x + M - y) / M : Nat)
  if u ≤ M-u then 1-t else -t

theorem realize (M x y : Nat) (hM : 0 < M) (hy : y ≤ M) :
    ((x : Int) + (M : Int)*correction M x y - (y : Int))^2 = (gap M x y : Int)^2 := by
  have he := congrArg Int.ofNat (Nat.div_add_mod (x+M-y) M)
  have hlt := Nat.mod_lt (x+M-y) hM
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at he
  unfold correction gap
  dsimp only
  split
  · rename_i hu
    rw [Nat.min_eq_left hu, Int.mul_sub, Int.mul_one]
    congr 1
    omega
  · rename_i hu
    rw [Nat.min_eq_right (Nat.le_of_not_ge hu), Int.mul_neg]
    have h : (x : Int) + -((M : Int)*↑((x+M-y)/M)) - (y : Int) =
        -(↑(M-(x+M-y)%M) : Int) := by omega
    rw [h]
    grind

end DyadicTrace.Center
