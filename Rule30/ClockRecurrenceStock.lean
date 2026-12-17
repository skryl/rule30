import Rule30.ClockRecurrenceTail

/-!
One prepared row for an infinite sequence of arithmetic tests.
Computing any particular site requires only a finite prefix. The
stage count is a truncation parameter in this algorithm and is not
an input to the mathematical definition of the machine.
-/
namespace Rule30.ClockRecurrence
open ClockPipeline

abbrev Stream := Nat → Stage

def distance (p : Stream) (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => span (p k)+distance p (k+1) n

def time (p : Stream) (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (p k).ticks+time p (k+1) n

def approx (p : Stream) (k : Nat) : Nat → Row
  | 0 => empty
  | n+1 => place (p k) (approx p (k+1) n)

def stock (p : Stream) (k : Nat) : Row :=
  fun i => approx p k (-i).toNat i

theorem length_le (p : Stream) (k n : Nat) : n≤distance p k n := by
  induction n generalizing k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := pos (p k)
    have := ih (k+1)
    rw [distance]
    omega

theorem extends_to (p : Stream) (k n m : Nat) (h : n≤m) :
    Same (approx p k n) (approx p k m) (-(distance p k n:Int)) := by
  induction n generalizing k m with
  | zero =>
    cases m with
    | zero => exact fun _ _ => rfl
    | succ m =>
      intro i hi
      rw [distance] at hi
      exact (upper _ _ _ (by omega)).symm
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [approx,approx,distance,
        show -(↑(span (p k)+distance p (k+1) n:Nat):Int) =
          -(distance p (k+1) n:Int)-span (p k) by omega]
      exact (ih _ _ (by omega)).place _

theorem stable (p : Stream) (k n : Nat) :
    Same (approx p k n) (stock p k) (-(distance p k n:Int)) := by
  intro i hi
  by_cases e : n≤(-i).toNat
  · exact extends_to p k n _ e i hi
  have := length_le p k (-i).toNat
  exact (extends_to p k (-i).toNat n (by omega) i (by omega)).symm

theorem more (p : Stream) (k : Nat) :
    stock p k=place (p k) (stock p (k+1)) := by
  funext i
  have e := length_le p (k+1) (-i).toNat
  have h := (stable p (k+1) (-i).toNat).place (p k) i (by omega)
  exact (stable p k ((-i).toNat+1) i (by rw [distance];omega)).symm.trans h

theorem cold (p : Stream) (k : Nat) (i : Int) (h : 0≤i) :
    stock p k i=false := by rw [more];exact upper _ _ _ h

end Rule30.ClockRecurrence
