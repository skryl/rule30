import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakePipeline

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The one raw comparison bit determines the entire subsequent
growth rate. The two initial modes already realize both choices
on ordinary runs. The diagnostic is a separate one-bit change
at the contact and is never required during execution.
-/

namespace Field.Wake.Pipeline
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Machine Machine.Finite

def station (p : Script) (j : Nat) := port p+962+152*j
def clock (p : Script) (j : Nat) := time p+9+(639+96*j)
def point (p : Script) (j : Nat) : Int := ↑(clock p j+9:Nat)-↑(station p j)
def site (p : Script) : Int := ↑(time p+9:Nat)-↑(port p)

variable (p : Script) (c test : Bool)

theorem grow (l : valid p ⟨c,0⟩) (j : Nat) :
    let b := fire p c test
    let y := steps (setup p c test) (clock p j)
    Running y (station p j) (if b then j else 0) (!b) ∧ drop y (station p j)=stock := by
  obtain ⟨h,d⟩ := stage p c false l
  rw [clock,steps_add,contact p c test l]
  exact trigger (by unfold port;omega) h d _ _

theorem signal (l : valid p ⟨c,0⟩) (j : Nat) :
    Rule30.run (row (setup p c test)) (clock p (j+1)+9) (point p (j+1))=
      (!fire p c test) := by
  change Machine.sample _ _ _=_
  rw [Machine.ordinary,clock,steps_add,steps_add,contact p c test l]
  obtain ⟨h,d⟩ := stage p c false l
  have a := report (by unfold port;omega) h d (fire p c test) j
  rw [steps_add] at a
  exact a

theorem scan (l : valid p ⟨c,0⟩) (j r : Nat) (v : r≤if fire p c test then j else 0) :
    Machine.sample (row (setup p c test)) (clock p j+(12*r+9)) (station p j)=
      ((if fire p c test then j else 0)==r) := by
  obtain ⟨h,d⟩ := grow p c test l j
  let i := if fire p c test then j else 0
  have e : i=r+(i-r) := (Nat.add_sub_of_le v).symm
  change Running _ _ i _ at h
  rw [e] at h
  have a := h.pulses.split.1.stock d stable
  rw [Machine.ordinary,steps_add,steps_add,zeroBit h.delay ((congrFun a 0).trans rfl)]
  change (i-r==0)=(i==r)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

def trial (v : Bool) := Rec.trial (row (setup p c test)) (time p+9) (site p) v

theorem changed (l : valid p ⟨c,0⟩) (v : Bool) (j : Nat) :
    Rule30.run (trial p c test v) (639+96*(j+1)+9) (point p (j+1))=(!v) := by
  have e := Rec.placed (setup p c test) (port p) (time p+9) v
    (clock p (j+1)+9) (station p (j+1)) (by unfold clock;omega)
  rw [show clock p (j+1)+9-(time p+9)=639+96*(j+1)+9 by unfold clock;omega,
    Rec.edited,run_eq,run_eq,contact p c test l] at e
  have y : RingScan.replace (set (rowAt p c false) (port p) (fire p c test))
      (port p) v=set (rowAt p c false) (port p) v := by
    funext r
    by_cases h : r=port p <;> simp [set,RingScan.replace,h]
  rw [y] at e
  obtain ⟨h,d⟩ := stage p c false l
  exact e.symm.trans (report (by unfold port;omega) h d v j)

end Field.Wake.Pipeline

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
