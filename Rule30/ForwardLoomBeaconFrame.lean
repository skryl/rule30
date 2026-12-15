import Rule30.ForwardLoomBeaconAlarm

/-! The same observations support the three-rule table 1, 01, 0.
One slot exposes a literal input triple. Its first digit acts as
the writer of the local singleton run. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
def triple (s : Job) : Word := [bit s,false,decide (s=some false)]
def display (x : Row) (n : Nat) : Word :=
  let y := run x (epoch n)
  [y (site n+44),y (site n+38),y (site n+20)]

variable {x : Row} {s : Job} {n : Nat}

open Tower.Sentry.Canal.Compare (base origin)

theorem Entry.triple (a : Entry x n s) : display x n=Beacon.triple s := by
  rw [display]
  rw [a.local (by decide) (by decide),a.local (by decide) (by decide),
    a.local (by decide) (by decide)]
  cases s with
  | none =>
    rw [installed,base,base,base,show ((site n+44-1)%533).toNat=43 by unfold site origin;omega,
      show ((site n+38-1)%533).toNat=37 by unfold site origin;omega,
      show ((site n+20-1)%533).toNat=19 by unfold site origin;omega]
    decide
  | some v =>
    rw [installed,board,show site n+44=site n-533+1+↑(576:Nat) by omega,Tower.Sentry.Canal.upper,
      show site n+38=site n-533+1+↑(570:Nat) by omega,Tower.Sentry.Canal.upper,
      show site n+20=site n-533+1+↑(552:Nat) by omega,Tower.Sentry.Canal.upper]
    cases v <;> decide

theorem Preset.switchOn (a : Preset x n false) : Sent (run (edit x n 0 20) 6) n 83 := by
  have h := (reversed a.reached (site n+20)).move 6
  rw [switch] at h
  have q := output (t:=6) (z:=0xde10de78baf19c) (u:=83)
    (by decide +kernel) (b:=site n) (h.trim (by omega))
  exact advance q.1 q.2

end Rule30.ForwardLoom.Beacon
