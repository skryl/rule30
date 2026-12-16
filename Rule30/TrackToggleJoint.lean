import Rule30.TrackToggleStep

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

/-- A synchronous finite-alphabet extension with an autonomous
Rule 30 projection. Both installation and the update have radius one. -/
structure Site where
  rawBit : Bool
  warm : Bool
  aux : Cell
  deriving DecidableEq, Repr

def install (l c r : Bool) : Site := ⟨c,false,⟨!l && !c && r,.void,false,false⟩⟩

def rule (l c r : Site) : Site :=
  ⟨localRule l.rawBit c.rawBit r.rawBit,true,
    if c.warm then update l.aux r.aux c.rawBit r.rawBit else l.aux⟩

def evolution (x : Row) : Nat → Int → Site
  | 0,i => install (x (i-1)) (x i) (x (i+1))
  | t+1,i => rule (evolution x t (i-1)) (evolution x t i) (evolution x t (i+1))

theorem rawRun (x : Row) (t : Nat) (i : Int) : (evolution x t i).rawBit=run x t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [evolution,rule,run,Rule30.step,ih]

theorem active (x : Row) (t : Nat) (i : Int) : (evolution x (t+1) i).warm=true := rfl

theorem delayed (x : Row) (t : Nat) (i : Int) :
    (evolution x (t+1) i).aux=sender x t i := by
  induction t generalizing i with
  | zero =>
    change (install (x (i-1-1)) (x (i-1)) (x (i-1+1))).aux=sender x 0 i
    rw [show i-1-1=i-2 by omega,show i-1+1=i by omega];rfl
  | succ t ih =>
    rw [evolution,rule]
    simp only [active,ite_true,ih,rawRun,sender]

end Rule30.TrackToggle
