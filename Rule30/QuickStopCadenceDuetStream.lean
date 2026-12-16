import Rule30.QuickStopCadenceDuetEntry

/-! A separate diagnostic experiment. One controllable moving pin suffices to write, read and restore an arbitrary bit on every lap. This proof makes no clock claim for arbitrary input streams. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

open Rotor.Front.Pair.Compass.Queue.Fast (Top)

def write (k : Nat) (b : Bool) (x : Row) := if b then x else toggle k x

def pairRow (f : Nat → Bool) : Nat → Row
  | 0 => base
  | n+1 => run (write (2*n+1) (f n) (run (write (2*n) (f n) (pairRow f n)) 11)) 11

def put (f : Nat → Bool) (n : Nat) := write (2*n) (f n) (pairRow f n)
def receive (f : Nat → Bool) (n : Nat) := run (put f n) 11
def reset (f : Nat → Bool) (n : Nat) := write (2*n+1) (f n) (receive f n)

theorem write_only (k : Nat) (b : Bool) (x : Row) (i : Int) :
    write k b x i≠x i ↔ b=false ∧ i=site k+1 := by
  cases b <;> simp [write,only]

variable (f : Nat → Bool)

theorem write_read (n : Nat) (h : Top (pairRow f n) (site (2*n)) (code (2*n) true)) :
    Top (put f n) (site (2*n)) (code (2*n) (f n)) ∧
    Top (receive f n) (site (2*n+1)) (code (2*n+1) (f n)) ∧
    Top (reset f n) (site (2*n+1)) (code (2*n+1) true) := by
  have a : Top (put f n) (site (2*n)) (code (2*n) (f n)) := by
    unfold put write
    cases f n
    · exact turn h
    exact h
  have r := forward a (Or.inl (by omega))
  refine ⟨a,r,?_⟩
  unfold reset write
  cases e : f n
  · rw [e] at r;exact turn r
  rw [e] at r;exact r

theorem ready (n : Nat) : Top (pairRow f n) (site (2*n)) (code (2*n) true) := by
  induction n with
  | zero => exact repeated 0
  | succ n ih =>
    have u := forward (write_read f n ih).2.2 (Or.inr rfl)
    rw [pairRow,Nat.mul_succ]
    exact u

theorem stream (n : Nat) :
    put f n (site (2*n)+1)=f n ∧
    receive f n (site (2*n+1)+1)=(!(f n)) ∧
    decode (unfoldFive (column (put f n) (site (2*n))))=start false (f n) ∧
    decode (unfoldFive (column (receive f n) (site (2*n+1))))=singleton (f n) ∧
    decode (unfoldFive (column (reset f n) (site (2*n+1))))=singleton true ∧
    append (read (reset f n) (site (2*n+1)))=[false,true] ∧
    decode (read (pairRow f (n+1)) (site (2*(n+1))))=start false true := by
  obtain ⟨a,b,c⟩ := write_read f n (ready f n)
  have y := (shape (ready f (n+1))).readout
  have e : 2*n%2=0 := by omega
  have o : (2*n+1)%2≠0 := by omega
  have y1 := (shape a).peek
  have y2 := (shape b).peek
  have y3 := (shape c).peek
  rw [stateAt,if_pos e] at y1
  rw [stateAt,if_neg o] at y2 y3
  rw [stateAt,if_pos (show 2*(n+1)%2=0 by omega)] at y
  refine ⟨?_,?_,y1,y2,y3,?_,y⟩
  · have m := a 1
    rw [code,if_pos e] at m
    rw [Int.natCast_one] at m;rw [m];cases f n <;> decide
  · have m := b 1
    rw [code,if_neg o] at m
    rw [Int.natCast_one] at m;rw [m];cases f n <;> decide
  rw [read_top c,code,if_neg o]
  decide

theorem unassisted (n : Nat) : pairRow (fun _ => true) n=run base (22*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairRow,ih]
    simp only [write,if_true,←run_add,Nat.mul_succ]

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
