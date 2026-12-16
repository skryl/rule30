import Rule30.CanalBallotPendingRoute

/-! The same unbounded reading schedule works for ordinary and
delayed pulses. Only 16 of the moving packet's bits are needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
open Meter.Thirteen.Cycle (pair solo)
open Screen (Seen)
set_option Elab.async false

def feed : Nat := 0xb43a3761b3+(0xadb <<< 41)
def pairRead (x : Row) (s : Int) := [x (s+25),x (s+24)]
def oneRead (x : Row) (s : Int) := [x (s+19)]
def twoRead (x : Row) (s : Int) := [x (s+2)]

variable {x : Row} {s b : Int} {p q c u v : Bool} {d : Nat}

set_option maxRecDepth 5300
set_option maxHeartbeats 7200000

private theorem firstCheck (h : d=0 ∨ d=13) :
    Screen.check 25 (· == 0xde719c) (33-d) 12 (Repair.band 57 feed)=true := by
  rcases h with rfl|rfl <;> decide +kernel

private theorem nextCheck (h : d=0 ∨ d=13) :
    Screen.check 19 (· == if d=0 then 0x6b29c else 0x5329c) (66-d)
      12 (Repair.band 57 feed)=true := by
  rcases h with rfl|rfl <;> decide +kernel

private theorem lastCheck (h : d=0 ∨ d=13) :
    Screen.check 2 (· == if d=0 then 3 else 2) (129-d)
      12 (Repair.band 57 feed)=true := by
  rcases h with rfl|rfl <;> decide +kernel

theorem periodic (h : Pulse x s) (a : d=0 ∨ d=13) :
    pairRead (run x (33-d)) (s-41)=pair ∧ oneRead (run x (66-d)) (s-41)=solo ∧
    twoRead (run x (129-d)) (s-41)=solo := by
  have f : Seen x (s-41) 12 57 feed := Train.slide
    (w:=0xb43a3761b3) (n:=16) (z:=0xadb) (t:=11) h (by decide +kernel) (by decide)
  have j := (Repair.project f (by decide) (firstCheck a)).2
  have k := (Repair.project f (by decide) (nextCheck a)).2
  have l := (Repair.project f (by decide) (lastCheck a)).2
  rw [pairRead,oneRead,twoRead,show s-41+25=s-41+1+↑(24:Nat) by omega,
    show s-41+24=s-41+1+↑(23:Nat) by omega,show s-41+19=s-41+1+↑(18:Nat) by omega,
    show s-41+2=s-41+1+↑(1:Nat) by omega,
    Train.low j (by decide),Train.low j (by decide),Train.low k (by decide),
    Train.low l (by decide)]
  rcases a with rfl|rfl <;> decide +kernel

theorem Seed.remote (h : Seed x b p q c) (a : admissible u v=true)
    (r : active p q c u v=true) (n : Nat) :
    let y := path x (b-41) u v
    let s := b-82-82*↑n
    pairRead (y (162+258*n)) s=pair ∧ oneRead (y (195+258*n)) s=solo ∧
    twoRead (y (258+258*n)) s=solo := by
  have l : late p q v=0 ∨ late p q v=13 := by unfold late;split <;> simp
  have z := periodic (h.deliver a r (2*n)).2 l
  rw [show b-41-41*↑(2*n)-41=b-82-82*↑n by omega,←later _ _ _ _ (by omega),
    ←later _ _ _ _ (by omega),←later _ _ _ _ (by omega),
    show 129+late p q v+129*(2*n)+(33-late p q v)=162+258*n by omega,
    show 129+late p q v+129*(2*n)+(66-late p q v)=195+258*n by omega,
    show 129+late p q v+129*(2*n)+(129-late p q v)=258+258*n by omega] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
