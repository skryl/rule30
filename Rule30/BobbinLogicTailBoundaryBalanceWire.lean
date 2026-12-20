import Rule30.BobbinLogicTailBoundaryBalanceRefill

/-! A smaller conditional port. Only the current command, phase and
stage select the two meter keys. Their raw zero strobe controls the rear
gate and recharge stock. No previous command or occupancy is supplied.
The external wires remain hypotheses. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
open RingScan (steps steps_add)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2500000

structure Pins where
  front : Digit
  stage : PC
  queue : Word

def pins (x : Cell) : Pins := ⟨x.gauge.pos,x.stage,x.queue⟩

def rear (z : Bool) : Pins → Pins
  | ⟨p,i,[]⟩ => ⟨p,i,[]⟩
  | ⟨p,i,b::w⟩ =>
    let u := w++if b then birth p else []
    ⟨p+1,if z then i+1 else i,if z then u++lows (delta i) else u⟩

def read (v : Pins) (z : Bool) := decide (z=true ∧ v.stage=1 ∧ v.front+1≠4)

def raw (x : RingScan.Tape) (n j : Nat) :=
  steps x (9696*j+2439) (n+14832*j+3718)

def Link (x : RingScan.Tape) (n : Nat) (v w : Pins) : Prop :=
  w=rear (strobe x n) v ∧
  ∀b u,v.queue=b::u → ∃s,Covers x n v.stage v.front b s

def Mounted (x : RingScan.Tape) (n : Nat) (v : Cell) :=
  Meter.State x n v.gauge.count (pair v.gauge)

theorem contactPins {x : RingScan.Tape} {n : Nat} {v : Cell} {w : Pins}
    (hn : 2≤n) (l : Live v.stage v.gauge) (m : Mounted x n v) (q : v.queue≠[])
    (d : Link x n (pins v) w) :
    w=pins (next v) ∧ Mounted (steps x 9696) (n+14832) (next v) ∧
      read (pins v) (strobe x n)=report v := by
  obtain ⟨i,s,_|⟨b,u⟩⟩ := v
  · contradiction
  obtain ⟨a,f⟩ := d
  obtain ⟨t,g⟩ := f b u rfl
  obtain ⟨h,_,e⟩ := refill (i:=i) (s:=s) (b:=b) hn l m g
  rw [a,e]
  by_cases z : (move i s b).count=0
  · rw [if_pos z] at h
    refine ⟨?_,?_,?_⟩
    · simp [pins,next,rear,finish,z,full];rfl
    · rw [next,finish,if_pos z];exact h
    · simp [pins,read,report,alert,z];rfl
  · rw [if_neg z] at h
    refine ⟨?_,?_,?_⟩
    · simp [pins,next,rear,finish,z];rfl
    · rw [next,finish,if_neg z];exact h
    · simp [pins,read,report,alert,z]

theorem start {x u : RingScan.Tape} {n : Nat} (m : Nat)
    (hn : 2≤n) (h : Meter.State x n 0 (false,false)) (d : drop x n=train 3 3 u) :
    Mounted (steps x 7272) (n+11124) (enter (load m)) ∧
    drop (steps x 7272) (n+11124)=u :=
  train_ok 3 3 hn h (by decide) d

structure Supply (x : RingScan.Tape) (n : Nat) (v : Nat → Pins) (m ticks : Nat) : Prop where
  room : 2≤n
  queue : v 0=pins (enter (load m))
  state : Mounted x n (enter (load m))
  link : ∀j,j<ticks → Link (steps x (9696*j)) (n+14832*j) (v j) (v (j+1))

theorem stuck (a : Cell) (h : a.queue=[]) (t : Nat) : report (run a t)=false := by
  have u : next a=a := by
    obtain ⟨_,_,w⟩ := a
    change w=[] at h
    subst w;rfl
  induction t with
  | zero =>
    obtain ⟨_,_,w⟩ := a
    change w=[] at h
    subst w;rfl
  | succ t ih => rw [run,u,ih]

theorem wire {x : RingScan.Tape} {n k m : Nat} {v : Nat → Pins} (r : m%5≠0)
    (s : Supply x n v (5^k*m) (time (load (5^k*m)) (9*k+2))) :
    let t := time (load (5^k*m)) (9*k+2)
    ∀j,j<t → (read (v j) (raw x n j)=true ↔ j+1=t) := by
  let w := load (5^k*m)
  let t := time w (9*k+2)
  let a := enter w
  have f : ∀j,j<t → (report (run a j)=true ↔ j+1=t) := first k m r
  have g (j : Nat) (l : j<t) : (run a j).queue≠[] := by
    intro e
    have c := (f (t-1) (by omega)).mpr (by omega)
    rw [show t-1=j+(t-1-j) by omega,run.add,stuck _ e] at c
    contradiction
  have o (j : Nat) (l : j≤t) :
      v j=pins (run a j) ∧ Mounted (steps x (9696*j)) (n+14832*j) (run a j) := by
    induction j with
    | zero => exact ⟨s.queue,s.state⟩
    | succ j ih =>
      obtain ⟨b,h⟩ := ih (by omega)
      have d := s.link j (show j<t by omega)
      rw [b] at d
      obtain ⟨y,z,_⟩ := contactPins (by have := s.room;omega) (live w j) h (g j (by omega)) d
      rw [run.add,Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc]
      exact ⟨y,z⟩
  dsimp only
  intro j l
  obtain ⟨b,h⟩ := o j (Nat.le_of_lt l)
  have d := s.link j l
  rw [b] at d
  have e := (contactPins (by have := s.room;omega) (live w j) h (g j l) d).2.2
  rw [b,raw,steps_add]
  exact (congrArg (· = true) e).to_iff.trans (f j l)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
