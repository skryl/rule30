import Rule30.CompassBellApertureSevenMirrorControl

/-!
A single 23-site patch carries three input wires. Each site is fixed
or a copy of one input, possibly complemented. The eight unmodified
flights have pairwise different first arrival times.
-/
namespace Rule30.Watched.Control.Seven.Edge.Octo
open FeedRail

abbrev State := Fin 8
abbrev Gate := Fin 256

def index (a b c : Bool) : State :=
  ⟨a.toNat+2*b.toNat+4*c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩

def payload (s : State) : Nat :=
  0x6596a4 ^^^ (if s.val.testBit 0 then 0x100400 else 0) ^^^
    (if s.val.testBit 1 then 0x0c0285 else 0) ^^^ (if s.val.testBit 2 then 0x42c10a else 0)

def patch (s : State) : Row := fun i =>
  if 1≤i ∧ i≤23 then (payload s).testBit (i-1).toNat else wall 0 i

def flight (N : Nat) (s : State) := shift (15*N) (patch s)
def time (N : Nat) := 129+70*N
def delay (s : State) : Nat := 7*[23,22,25,27,33,24,26,29][s.val]!
def arrival (N : Nat) (s : State) := delay s+70*N
def rounds (s : State) := arrival 4 s/7

def exits (s : State) :=
  journey (rounds s) (capture (flight 4 s) (38+7*rounds s))

theorem shiftFlight (N k : Nat) (s : State) :
    flight (N+k) s=shift (15*k) (flight N s) := by
  rw [flight,flight,←shifts,←Nat.left_distrib]

theorem ready {N : Nat} {s : State} : Stable (flight N s) := by
  intro i h
  rw [flight,shift,patch,if_neg (by omega),wall,wall,show (i-↑(15*N:Nat))%15=i%15 by omega]

theorem times (s : State) :
    129<delay s ∧ 7*rounds s=arrival 4 s := by decide +revert +kernel

theorem distinct (N : Nat) (s t : State) :
    arrival N s=arrival N t ↔ s=t := by
  rw [arrival,arrival,Nat.add_right_cancel_iff]
  decide +revert +kernel

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

theorem valid (s : State) : exits s=true := by decide +revert +kernel

theorem natural {N : Nat} (s : State) (h : 4≤N) :
    First (flight N s) (arrival N s) := by
  have e := transmit ready (valid s) (N-4)
  rw [←shiftFlight,Nat.add_sub_of_le h,(times s).2,arrival,
    show delay s+70*4+70*(N-4)=arrival N s by unfold arrival;omega] at e
  exact e

theorem quiet {N : Nat} (u : 4≤N) (s : State) :
    ∀ i<time N,¬alarm.fires (run (flight N s) i) := by
  intro i h
  exact (natural s u).2 i (by have := (times s).1;unfold time at h;unfold arrival;omega)

end Rule30.Watched.Control.Seven.Edge.Octo
