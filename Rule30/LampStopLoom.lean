import Rule30.TritProgram
import Rule30.TrackSpoolCrossTape

/-!
A streamed cross-lane pass with a common western receiver. Each group
of eight trit commands is local to one input bit. An ordinary copy
preserves the phase, the last copy passes the updated phase forward.
The receiver sees no letter or phase during preparation.
-/
namespace Rule30.LampStop.Loom
open Packet TritLatch TrackSpool
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- A pair of swaps and one noninvertible command suffice for the
four fixed words. Commands are in execution order. -/
def group (last b : Bool) : Commands :=
  if b then [1,0,0,0,1,0,1,0]
  else if last then [0,0,0,0,0,2,0,1] else [0,0,0,0,0,0,0,0]

def copies : Nat → Bool → Commands
  | 0,b => group true b
  | n+1,b => group false b ++ copies n b

def program (n : Nat) (bs : Word) := bs.flatMap (copies n)
def prepare (n : Nat) : Loader := fun bs => (stateBit true,program n bs)
def layout (n : Nat) := encoding (prepare n)
def width (n k : Nat) := 8*(n+1)*k
def date (n k : Nat) := 216*width n k+21

theorem size (c b : Bool) : (group c b).length=8 := by
  cases c <;> cases b <;> rfl

theorem block (n : Nat) (b : Bool) : (copies n b).length=8*(n+1) := by
  induction n with
  | zero => exact size _ _
  | succ n ih => rw [copies,List.length_append,size,ih];omega

theorem length (n : Nat) (bs : Word) : (program n bs).length=width n bs.length := by
  induction bs with
  | nil => simp [program,width]
  | cons b bs ih =>
    rw [program,List.flatMap_cons,List.length_append,block,←program,ih,List.length_cons]
    unfold width
    rw [Nat.mul_succ _ bs.length,Nat.add_comm]

theorem act (c p b : Bool) :
    trit.execute (stateBit p) (group c b)=stateBit (if c && !b then !p else p) := by
  cases c <;> cases p <;> cases b <;> decide +kernel

theorem update (n : Nat) (p b : Bool) :
    trit.execute (stateBit p) (copies n b)=stateBit (if b then p else !p) := by
  induction n with
  | zero => cases b <;> exact act _ _ _
  | succ n ih =>
    rw [copies,Machine.execute_append,act]
    exact ih

theorem phase (n : Nat) (p : Bool) (bs : Word) :
    trit.execute (stateBit p) (program n bs)=stateBit (Depth.scan (n+1) p bs).1 := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    rw [program,List.flatMap_cons,Machine.execute_append,update,←program,ih,Depth.scan]

theorem common (n : Nat) (bs cs : Word) (h : bs.length=cs.length)
    (i : Int) (hi : i≤ -216*(width n bs.length:Int)) :
    (layout n).row bs i=(layout n).row cs i := by
  apply independent
  · exact (length n bs).trans (by rw [h];exact (length n cs).symm)
  · simpa only [prepare,length] using hi

theorem report (n : Nat) (bs : Word) (t : Nat) :
    pulse.fires (run ((layout n).row bs) t) ↔
      date n bs.length≤t ∧ (t-date n bs.length)%17=0 ∧ (Depth.scan (n+1) true bs).1=true := by
  have u := activated (prepare n) bs _ (phase n true bs) t
  simpa only [prepare,length,date] using u

theorem alarm (n : Nat) (bs : Word) (t : Nat) :
    pulse.fires (run ((layout n).row bs) t) ↔
      date n bs.length≤t ∧ (t-date n bs.length)%17=0 ∧ bs.count false%2=0 := by
  rw [report,Depth.carry]
  by_cases a : bs.count false%2=1
  · rw [decide_eq_true a];simp [a]
  rw [decide_eq_false a];simp [show bs.count false%2=0 by omega]

end Rule30.LampStop.Loom
