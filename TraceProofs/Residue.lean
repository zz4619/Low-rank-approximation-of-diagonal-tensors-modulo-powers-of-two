import Std

/-! Finite modular part of the real-embedding construction.
This module takes the algebraic data as hypotheses. The dyadic root is
proved in TraceProofs.Lift. The order and the real estimates are developed
in the paper. All scalar computations allow negative integers. -/
namespace DyadicTrace
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {A : Type} [CommRing A]

/-- If the divided difference of u lies in the order, multiplying by
e makes evaluation at a modular root exact up to a multiple of M.
The ambient algebra can be larger than the order, as θ need not be integral. -/
theorem divided (e θ u w : A) (r v M t : Int)
    (hp : e * (θ - (r : A)) = ((M * t : Int) : A))
    (hu : u - (v : A) = (θ - (r : A)) * w) :
    e*u = (v : A)*e + (M : A)*((t : A)*w) := by
  grind

/-- The exact residue relation for a vector selected by subtracting
two modular representatives in the same box. -/
theorem collision (e a b c d : A) (i j M : Int)
    (ha : a = (i : A)*e + (M : A)*c)
    (hb : b = (j : A)*e + (M : A)*d) :
    a-b = ((i-j : Int) : A)*e + (M : A)*(c-d) := by
  grind

/-- The elements lying on one residue line. -/
def OnLine (M : Int) (e x : A) : Prop :=
  ∃ (a : Int) (y : A), x = (a : A)*e + (M : A)*y

theorem stable {M : Int} {e x u : A} {v : Int} (hx : OnLine M e x)
    (hu : ∃ z : A, e*u = (v : A)*e + (M : A)*z) :
    OnLine M e (x*u) := by
  obtain ⟨a, y, ha⟩ := hx
  obtain ⟨z, hz⟩ := hu
  exact ⟨a*v, (a : A)*z + y*u, by grind⟩

theorem eigen {M : Int} {e x u : A} {v : Int} (hx : OnLine M e x)
    (hu : ∃ z : A, e*u = (v : A)*e + (M : A)*z) :
    ∃ y : A, x*u = (v : A)*x + (M : A)*y := by
  obtain ⟨a, y, ha⟩ := hx
  obtain ⟨z, hz⟩ := hu
  exact ⟨(a : A)*z + y*u - (v : A)*y, by grind⟩

def mulList (x : A) : List A → A
  | [] => x
  | a :: t => mulList (x*a) t

/-- An arbitrary number of legs, even with repeated labels. -/
theorem word {M : Int} {e x : A} (hx : OnLine M e x)
    (v : A → Int) (hu : ∀ a, ∃ z : A, e*a = (v a : A)*e + (M : A)*z)
    (l : List A) :
    ∃ y : A, mulList x l = ((l.map v).prod : A)*x + (M : A)*y := by
  induction l generalizing x with
  | nil =>
    exact ⟨0, by simp only [mulList, List.map_nil, List.prod_nil]; grind⟩
  | cons u t ih =>
    obtain ⟨w, hw⟩ := ih (stable hx (hu u))
    obtain ⟨z, hz⟩ := eigen hx (hu u)
    refine ⟨w + ((t.map v).prod : A)*z, ?_⟩
    simp only [mulList, List.map_cons, List.prod_cons]
    grind

/-- After denominator clearing the remainder is divisible by 2^(d+q).
Here f is any integral linear form, in particular the integral trace. -/
theorem traceBlock {d q : Nat} {e x : A} (hx : OnLine (2^(d+q)) e x)
    (v : A → Int) (hu : ∀ a, ∃ z : A, e*a = (v a : A)*e + ((2^(d+q) : Int) : A)*z)
    (f : A → Int)
    (hf : ∀ (a b : Int) (s t : A), f ((a : A)*s + (b : A)*t) = a*f s + b*f t)
    (l : List A) :
    ∃ g : Int, f (mulList x l) = f x * (l.map v).prod + 2^d*(2^q*g) := by
  obtain ⟨w, hw⟩ := word hx v hu l
  refine ⟨f w, ?_⟩
  rw [hw, hf, Int.pow_add, Int.mul_assoc, Int.mul_comm (l.map v).prod]

end DyadicTrace
