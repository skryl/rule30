import Rule30.ForwardLoomSieveClock
import Rule30.ForwardLoomSievePhase

/-! The initial layout uses the literal fields twice, once in
the Queue launch and once as independent pairs for the receiver. -/
namespace Rule30.ForwardLoom.Sieve
open HiddenTile
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open Rotor.Front.Pair.Compass.Queue.Fast renaming raw → header

def plan (d : Nat) (u v : Bits) (b : Bool) : Gate.Layout where
  q := offered d u v b
  k := address d+1
  t := time d u v
  vs := Mirror.masks u v
  room := (Mirror.matrix_eval _).2.1
  order := Focus.orderOf (header program)
  speed := speed d u v b

def clock (d : Nat) (u v : Bits) (b : Bool) := (plan d u v b).clock
def physical (d : Nat) (u v : Bits) (b : Bool) := (plan d u v b).physical
def cut (d : Nat) (u v : Bits) (b : Bool) := (plan d u v b).edit
def point (d : Nat) (u v : Bits) := Gate.cell (Mirror.masks u v).length (time d u v)
def date (d : Nat) (u v : Bits) := Gate.date (Mirror.masks u v).length (time d u v)
def value (u v : Bits) (b : Bool) := Gate.value (Mirror.masks u v) b

variable {d : Nat} {u v : Bits} {b : Bool}

theorem loaded (d : Nat) (u v : Bits) (b : Bool) : (clock d u v b).Loaded program :=
  (plan d u v b).loaded (active d u v b)

private theorem identity (p : Gate.Layout) : p.clock.x=p.physical := rfl

theorem actual (d : Nat) (u v : Bits) (b : Bool) :
    (clock d u v b).x=physical d u v b := identity (plan d u v b)

theorem entry (d : Nat) (u v : Bits) (b : Bool) :
    (clock d u v b).E=launch 0 (raw d u v b) := rfl

theorem location (d : Nat) (u v : Bits) (b : Bool) :
    (clock d u v b).tap (address d+1)+↑(time d u v)=point d u v :=
  (plan d u v b).moving

theorem timer (d : Nat) (u v : Bits) (b : Bool) :
    time d u v=(clock d u v b).P*age d u v := rfl

theorem sample (h : Fits d u v) (b : Bool) : (plan d u v b).sample=b :=
  ((plan d u v b).received).trans (phase h b)

theorem contact (h : Fits d u v) (b : Bool) :
    run (physical d u v b) (time d u v) (point d u v)=b :=
  ((plan d u v b).actual).trans (sample h b)

theorem sensed (h : Fits d u v) (b : Bool) :
    let q := clock d u v b
    q.row (age d u v) (q.tap (address d+1))=b :=
  ((plan d u v b).contact (age d u v) rfl).trans (sample h b)

theorem reports (d : Nat) (u v : Bits) (b : Bool) (j : Nat) :
    (clock d u v b).RawReport (shape program) 22 j 0 ↔ Mark (At (beginAt d u v b) j) :=
  ((clock d u v b).rawMarkedStep (p:=target) (loaded d u v b)
    ((clock d u v b).start (entry d u v b)) j).symm

theorem result (h : Fits d u v) : value u v b=true ↔ Accept u v b := by
  have e := (Mirror.pin u v (h.1.trans h.2.symm)).trans (SparseTag.weights u v)
  rw [value,Gate.value,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,e,Accept]
  simp

theorem alarm (h : Fits d u v) (b : Bool) :
    Mirror.Report (run (physical d u v b)) (date d u v) (value u v b) := by
  have e := (plan d u v b).response
  rw [sample h b] at e
  exact e

theorem edited (h : Fits d u v) (b : Bool) :
    Mirror.Report (cut d u v b) (date d u v) (value u v (!b)) := by
  have e := (plan d u v b).intervention
  rw [sample h b] at e
  exact e

theorem answer (h : Fits d u v) :
    Elm.alarm (run (physical d u v b)) ↔ Reaches (beginAt d u v b) :=
  (alarm h b).1.1.trans ((result h).trans (source h).symm)

theorem instantaneous (h : Fits d u v) :
    Elm.detector.eventually (physical d u v b) ↔ Reaches (beginAt d u v b) :=
  (alarm h b).1.2.1.trans ((result h).trans (source h).symm)

end Rule30.ForwardLoom.Sieve
