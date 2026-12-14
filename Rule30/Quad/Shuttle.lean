import Rule30.Quad.RadialWord
import Rule30.Quad.RadialTransfer

/-!
A literal one-bit record at a programmed distance from home.
The outward leg clears every site through the one immediately
preceding the record. The return leg takes the uncoded bit at
the record, even on rows with an arbitrary replacement there.
-/
namespace Rule30.Quad.Shuttle
open Motion (Left Tape)
open ReturnMemory (Out departing)
open FiniteDriver (Machine)
open Compact (Suffix)

def land (v : Tape) := Motion.code v Flight.receive
def line (m : Nat) (v : Tape) := Flight.send (departing (land v) m)
def driver (m : Nat) :=
  (Adapter.driver Flight.block 28 14).comp
    ((MotionDriver.leave m).comp (MotionDriver.emit Flight.receive))

def ticks (m : Nat) := 14+10*m+8
def packed (m a : Nat) := Compact.drive (Compact.back (Flight.project a) m) 213 8

theorem high (v : Tape) : land v 0=true := rfl

theorem drives (m : Nat) (v : Tape) : (driver m).run v=line m v := by
  rw [driver,Machine.combine,Adapter.feed_run,Machine.combine,
    MotionDriver.leave_ok,MotionDriver.emit_ok]
  rfl

theorem delayed (m : Nat) : (driver m).delayed := fun _ _ => rfl

variable {x : Row} {j : Int} {m n d a : Nat} {v : Tape}

theorem carry (h : Left x j (line m v)) :
    Left (run x (ticks m)) (j-14+↑m) v ∧
    run x (ticks m) (j-14+↑m+1)=x (j+1) := by
  obtain ⟨p,q⟩ := Flight.transmit h
  have w := q.advance (k:=m) p (high v)
  have z := Flight.deliver w.1 w.2
  rw [ticks,run_add,run_add]
  exact ⟨z.1,z.2.1⟩

theorem move (h : Left x j (line m v)) (s : Suffix x (j+1) a) :
    Suffix (run x (ticks m)) (j-14+↑m+1) (packed m a) := by
  obtain ⟨p,q⟩ := Flight.transmit h
  have w := q.advance (k:=m) p (high v)
  have z := (Flight.project_ok h s).back (n:=m) q p (high v)
  rw [ticks,run_add,run_add]
  exact z.script (Flight.deliver w.1 w.2).2.2

def mark (n : Nat) : Int := ↑(14*n)
def launch (n d : Nat) := line (14+(d+14*n))
def arrival (n d : Nat) := 162+140*n+10*d
def depart (n d : Nat) := packed (14+(d+14*n))

theorem outward (h : Left x j (launch n d v)) :
    Left (run x (arrival n d)) (j+↑d+mark n) v ∧
    run x (arrival n d) (j+↑d+mark n+1)=x (j+1) := by
  have u := carry (m:=14+(d+14*n)) h
  rwa [ticks,show 14+10*(14+(d+14*n))+8=arrival n d by unfold arrival; omega,
    show j-14+↑(14+(d+14*n))=j+↑d+mark n by unfold mark; omega] at u

theorem written (h : Left x j (launch n d v)) (s : Suffix x (j+1) a) :
    Suffix (run x (arrival n d)) (j+↑d+mark n+1) (depart n d a) := by
  have u := move (m:=14+(d+14*n)) h s
  rw [ticks,show 14+10*(14+(d+14*n))+8=arrival n d by unfold arrival; omega,
    show j-14+↑(14+(d+14*n))=j+↑d+mark n by unfold mark; omega] at u
  exact u

def inward : Nat → Tape → Tape
  | 0, v => v
  | n+1, v => line 0 (inward n v)

def receiver : Nat → Machine
  | 0 => Machine.identity
  | n+1 => (driver 0).comp (receiver n)

def collect : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => collect n (packed 0 a)

def delay (n : Nat) := 22*n

theorem receives (n : Nat) (v : Tape) : (receiver n).run v=inward n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [receiver,Machine.combine,drives,ih,inward]

theorem home (h : Left x (j+mark n) (inward n v)) :
    Left (run x (delay n)) j v ∧ run x (delay n) (j+1)=x (j+mark n+1) := by
  induction n generalizing x with
  | zero => simpa [mark,delay,run,inward] using h
  | succ n ih =>
    have a := carry (m:=0) (v:=inward n v) h
    rw [show j+mark (n+1)-14+↑(0:Nat)=j+mark n by unfold mark; omega] at a
    rw [show delay (n+1)=ticks 0+delay n by unfold delay ticks; omega,run_add]
    exact ⟨(ih a.1).1,(ih a.1).2.trans a.2⟩

theorem collected (h : Left x (j+mark n) (inward n v)) (s : Suffix x (j+mark n+1) a) :
    Suffix (run x (delay n)) (j+1) (collect n a) := by
  induction n generalizing x a with
  | zero => simpa [mark,delay,run,collect] using s
  | succ n ih =>
    have b := (carry (m:=0) (v:=inward n v) h).1
    have c := move (m:=0) (v:=inward n v) h s
    rw [show j+mark (n+1)-14+↑(0:Nat)=j+mark n by unfold mark; omega] at b c
    rw [show delay (n+1)=ticks 0+delay n by unfold delay ticks; omega,run_add]
    exact ih b c

theorem edit {i : Int} (h : Left x j v) (hi : j<i) (b : Bool) :
    Left (Radial.put x i b) j v := by
  intro k
  rw [Radial.put,if_neg (by omega)]
  exact h k

theorem reload (h : Left x (j+mark n) (inward n v)) (b : Bool) :
    let y := Radial.put x (j+mark n+1) b
    Left (run y (delay n)) j v ∧ run y (delay n) (j+1)=b ∧
    ∀ t : Nat, ∀ i>j+mark n+1+↑t, run y t i=run x t i := by
  have u := home (edit (i:=j+mark n+1) h (by omega) b)
  exact ⟨u.1,by simpa [Radial.put] using u.2,Radial.protects _ _ _⟩

theorem cleared (h : Left x j v) {i : Int} (hi : i≤j) :
    x i = v (j-i).toNat := by
  have u := h (j-i).toNat
  rwa [show j-↑(j-i).toNat=i by omega] at u

end Rule30.Quad.Shuttle
