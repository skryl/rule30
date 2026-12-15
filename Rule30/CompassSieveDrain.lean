import Rule30.CompassSieveTravel

/-!
On equality the whole pop history survives on the actual board. The
exact last input-dependent event lights the very same ray that later
supplies the stationary answer. The terminal pulse alone is not a
valid halt marker on the other inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Queue (launch Event skip)
open Queue.Station (Same Travel)
open Abacus (walk)

def commands (n : Nat) := pops n (mask n).length
def terminal (n : Nat) := 3*commands n
def localBoard (n a b : Nat) := Queue.Station.view table (tape n a b) (k n) (ticks n b)

theorem preserved (n a b : Nat) :
    Same q (k n) (localBoard n a b) (Queue.install table 0 (tape n a b)) :=
  Queue.Station.opened _ _ _ _

theorem finalWord (n a : Nat) (l : a≤n) :
    Path.word table 0 (tape n a a) (commands n)=[] ∧
    ∀ i<commands n, Path.word table 0 (tape n a a) i≠[] := by
  have h := matched n a (mask n) l
  have f (i : Nat) : Path.word table 0 (tape n a a) i=
      (walk (installed n (mask n) a a) i).tape := rfl
  constructor
  · rw [f,commands,pops,Abacus.walkAdd,h.reach,
      show walk (Abacus.terminal source) 1=Abacus.empty source from Abacus.exhaust source]
    rfl
  intro i e
  rw [f]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with d|d
  · rw [d,h.reach]
    exact (by decide : [true]≠[])
  exact (h.safe i d).1

theorem drains (n a : Nat) (l : a≤n) :
    ∃ t, Travel table (localBoard n a a) (commands n) t ∧
      Event table.size (Queue.data table).length (q.after (localBoard n a a) t)
        true (skip (terminal n) false) ∧
      launch 0 (tape n a a)+t=2^terminal n := by
  obtain ⟨f,g⟩ := finalWord _ _ l
  have z : 0+3*commands n+2≤k n := by rw [Nat.zero_add];exact Nat.le_refl _
  have y := Path.drains (preserved n a a) f g z
  rw [Nat.zero_add] at y
  exact y

theorem pulse (n a : Nat) (t : Nat) (e : launch 0 (tape n a a)+t=2^terminal n) (l : a≤n) :
    let u := t+skip (terminal n) false
    u<date n a ∧ sample n a a u=true ∧ sample n a a (date n a)=true := by
  let u := t+skip (terminal n) false
  have h : origin n (mask n) a a+u=2^k n := by
    change launch 0 (tape n a a)+(t+skip (terminal n) false)=2^(terminal n+2)
    rw [←Nat.add_assoc,e,Queue.skip,if_neg (by decide : ¬false=true),Nat.pow_succ,
      Nat.pow_add 2 (terminal n) 2]
    omega
  refine ⟨?_,?_,by simpa only [picked,decide_eq_true (rfl : a=a)] using captured _ _ _ (Nat.le_refl _) l⟩
  · have g := scheduled _ _ l
    change origin n (mask n) a a+date n a=2^(k n+2)+(choose n).offset at g
    rw [Nat.pow_add] at g
    have := Nat.two_pow_pos (k n)
    change u<date n a
    omega
  rw [value,h,Queue.Degree.tap,←Nat.mul_one (2^k n),q.active]
  decide

end Rule30.Rotor.Front.Pair.Compass.Sieve
