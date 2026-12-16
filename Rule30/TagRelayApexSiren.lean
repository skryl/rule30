import Rule30.TagRelayApexSirenLand
import Rule30.TagRelayApexPeriod
import Rule30.TagRelayApexBeaconStream

/-! The same physical command on every visit. There is one transient
path to a permanently recurring flag, a two-cycle of ordinary packets
and an absorbing empty label. The flag is the only label numbered five. -/
namespace Rule30.TagRelay.Apex.Siren
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed phase)

def spins : Nat := 8
def visit : Nat := 17380
def step : Finish := Land.finish
def program : Stream.Program := fun _ => step.command spins
def row (i : Nibble) := Stream.input program i
def position (i : Nibble) (n : Nat) := Stream.state program i n
def move (i : Nibble) := phase (Land.arrive i) spins
def Prepared (x : Row) (i : Nibble) := Ready x (Stream.tape program 0) i

def start : Nibble := 13
def sourceOne : Nibble := 15
def queued : Nibble := 12
def ordinary : Nibble := 3
def pause : Nibble := 6
def zero : Nibble := 4
def empty : Nibble := 8
def labels : List Nibble := [start,sourceOne,queued,5,ordinary,pause,zero,empty]

theorem transitions :
    move start=sourceOne ∧ move sourceOne=queued ∧ move queued=5 ∧ move 5=5 ∧
    move ordinary=pause ∧ move pause=ordinary ∧ move zero=empty ∧ move empty=empty := by
  decide +kernel

theorem clock (n : Nat) : Stream.clock program n=visit*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stream.clock,ih,Nat.mul_succ];rfl

theorem repeats (n : Nat) : Echo.Repeats program n := fun _ => rfl
theorem periodic (n : Nat) : Stream.tape program n=Stream.tape program 0 := (repeats n).tape

theorem loaded (i : Nibble) : Prepared (row i) i := placed _ _

variable {x : Row} {i : Nibble}

theorem ready (g : Prepared x i) (n : Nat) :
    Prepared (run x (visit*n)) (position i n) := by
  rw [←clock]
  exact (repeats n).ready g

theorem launch (g : Prepared x i) :
    Ready x (step.issue spins (Stream.tape program 0)) i := by
  have h := Stream.installed program 0
  rw [periodic (0+1)] at h
  exact ⟨g.base.trans h,g.word⟩

theorem next (i : Nibble) (n : Nat) : position i (n+1)=move (position i n) := rfl

theorem later (i : Nibble) (n m : Nat) :
    position i (n+m)=position (position i n) m := (repeats n).state_eq i m

theorem entered : position start 3=5 := by decide +kernel
theorem recurring (n : Nat) : position 5 n=5 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next,ih];decide +kernel

theorem train (n : Nat) : position start (3+n)=5 := by rw [later,entered,recurring]

theorem onset (n : Nat) : position start n=5 ↔ 3≤n := by
  by_cases h : 3≤n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact iff_of_true (train k) h
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem quiet (i : Nibble) (h : i∈[ordinary,pause,zero,empty]) (n : Nat) :
    position i n≠5 := by
  have a : position i n∈[ordinary,pause,zero,empty] := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [next]
      exact (show ∀v : Nibble,v∈[ordinary,pause,zero,empty] →
        move v∈[ordinary,pause,zero,empty] by decide +kernel) _ ih
  intro b
  rw [b] at a
  exact (show (5:Nibble)∉[ordinary,pause,zero,empty] by decide) a

theorem regular : Beacon.regular false program :=
  fun _ => Beacon.finish step (k:=spins) (by decide)

theorem alarm (g : Prepared x i) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ ∃n,t=visit*n+2109 ∧ position i n=5 := by
  rw [Beacon.stream g regular]
  simp only [clock,position]

theorem sends (g : Prepared x start) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ ∃n,t=visit*n+2109 ∧ 3≤n := by
  rw [alarm g];simp only [onset]

theorem rejects (g : Prepared x i) (h : i∈[ordinary,pause,zero,empty]) (dense : Bool) (t : Nat) :
    ¬Beacon.found false dense x t := by
  rintro a
  obtain ⟨n,_,e⟩ := (alarm g dense t).mp a
  exact quiet _ h n e

end Rule30.TagRelay.Apex.Siren
