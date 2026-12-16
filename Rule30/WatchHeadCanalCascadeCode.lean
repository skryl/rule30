import Rule30.WatchHeadCanalCascade

import Rule30.WatchHeadCanalMeterThirteenSplitLineResult

/-! The first 16 cells are the original sender. The independent
selector has two bits at +17 and +19, with +19 active low. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
open Meter.Thirteen.Two (Data)
open Meter.Thirteen.Split (seed)

def packed (p q : Data) :=
  0xf499564a5c100000+seed p+65536*q.1.toNat+262144*(!q.2).toNat

def slow (a : Bool) (q : Data) := a && q.1 && q.2

def delays : List Hop :=
  [⟨298,0x5edb⟩,⟨402,0x5edb⟩,⟨246,0x5edb⟩,
   ⟨402,0x947b⟩,⟨376,0x1adb⟩,⟨129,0xadb⟩]

def plan (a : Bool) (q : Data) :=
  if slow a q then delays else [⟨142+13*a.toNat,0xadb⟩]

def extra (a : Bool) (q : Data) := 81*(slow a q).toNat

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem checked (a : Bool) (q : Data) :
    checkLine (packed (a,true) q) (plan a q)=true ∧ need (plan a q)≤1623 ∧
    (plan a q).length≤6 ∧
    total (plan a q)=129*(plan a q).length+13*(1+a.toNat+extra a q) := by
  rcases q with ⟨c,d⟩
  cases a <;> cases c <;> cases d <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
