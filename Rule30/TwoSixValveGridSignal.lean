import Rule30.TwoSixValveGridRun

/-!
Physical halt samples on one unedited trajectory. At checkpoint n+1,
read the first bit of the guard written at instruction n. Its ray
number depends only on the initial dimensions and n. The sample
time still uses the moving writer's feedback.
-/
namespace Rule30.Two.Six.Valve.Grid
open Ray (Table)
open Ray.Field (Board)

variable {m : Nat} (p : Table m) (c : Ray.State m)

def elapsed (n : Nat) :=
  ((state p c (n+1)).board.width-(state p c n).board.width)/2

def date : Nat → Nat
  | 0 => before (Log.input p c)
  | n+1 => date n+elapsed p c n

theorem timing (n : Nat) : 0<elapsed p c n ∧
    (state p c (n+1)).board=(state p c n).board.after (elapsed p c n) := by
  obtain ⟨k,a,y⟩ := positive (ready p c n)
  have t : state p c (n+1)=step (state p c n) false := Log.next_step ..
  have b : elapsed p c n=k := by
    rw [elapsed,t,y]
    simp only [Board.after];omega
  rw [t,b]
  exact ⟨a,y⟩

theorem later (n : Nat) : date p c n<date p c (n+1) := by
  rw [date]
  exact Nat.lt_add_of_pos_right (timing p c n).1

theorem installed (n : Nat) :
    (state p c n).board=(install (Log.input p c)).after (date p c n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(timing p c n).2,ih,Log.after_add,date]

def index (n : Nat) := alarm (Ray.ROM.length m) (count m (initialCount c) (initialWidth c) n)

def tap (n : Nat) := (install (Log.input p c)).tap (index c n)

def sample (n t : Nat) := run (install (Log.input p c)).row t (tap p c n+↑t)

theorem raw (n t : Nat) :
    sample p c n t=((install (Log.input p c)).after t).read (index c n) := by
  rw [Board.read,(calibrated _).stable]
  rfl

theorem report (n : Nat) :
    sample p c n (date p c (n+1))=true ↔
      Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  have a := signal (ready p c n) false
  have h : state p c (n+1)=step (state p c n) false := Log.next_step ..
  rw [←h,(layout p c n).1,Relay.next,Relay.unchanged,←Log.next_step (Finite.step p),
    (Finite.record p c (n+1)).1] at a
  rw [raw,←installed,index,a,bit_iff]
  rfl

theorem equivalent :
    Halts (Two.step p) (Two.stopped p) c ↔ ∃ n, sample p c n (date p c (n+1))=true := by
  constructor
  · rintro ⟨n,h⟩
    have a := Two.fixed h 1
    rw [iterateSource,iterateSource] at a
    exact ⟨n,(report p c n).mpr (by rw [Log.next_step,a];exact h)⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,(report p c n).mp h⟩

end Rule30.Two.Six.Valve.Grid
