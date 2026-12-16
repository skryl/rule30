import Rule30.MovingReelDetector
import Rule30.DoubleRelayBobbinTrackLatchFixed

/-! A three-pin stationary test and regenerative return. Only 110 selects the active orbit. The same forty operations repeat on both inputs. -/
namespace Rule30.Copper.Peal
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def slots (j : Nat) := j%40=0 ∨ j%40=10 ∨ j%40=20 ∨ j%40=34
instance (j : Nat) : Decidable (slots j) := by unfold slots;infer_instance

def readout (j : Nat) : Twin.Bits :=
  if slots j then (true,false)
  else if j%40=39 then (false,true)
  else (true,true)

def code (g : Bool) (j : Nat) := if g then readout j else (false,false)
def state (g : Bool) (j : Nat) := datum (code g j)
def start (a b c : Bool) : Register := ⟨a,b,!c⟩

def program : Program := fun j z =>
  code (decide (z=(state true (j+39)).tally)) j

theorem same {j k : Nat} (h : j%40=k%40) : readout j=readout k := by
  simp only [readout,slots,h]

theorem repeated : Cyclic program 0 40 := by
  refine ⟨by decide,fun j _ => ?_⟩
  funext z
  simp only [program,state,code,same (show (j+40+39)%40=(j+39)%40 by omega),
    same (show (j+40)%40=j%40 by omega)]

theorem separated (i j : Nat) : (state false i).tally ≠ (state true j).tally := by
  unfold state code readout
  simp only [Bool.false_eq_true,if_false,if_true]
  split <;> first | decide | (split <;> decide)

theorem update (g : Bool) (j : Nat) :
    (state g j).advance (program (j+1))=state g (j+1) := by
  have a : decide ((state g j).tally=(state true (j+1+39)).tally)=g := by
    cases g
    · exact decide_eq_false (separated _ _)
    apply decide_eq_true
    rw [state,state,code,code,same (show (j+1+39)%40=j%40 by omega)]
  rw [Register.advance,program,a];rfl

theorem load (a b c : Bool) :
    (start a b c).advance (program 0)=state (a && b && c) 0 := by
  cases a <;> cases b <;> cases c <;> rfl

theorem raw (g : Bool) (j : Nat) :
    (state g j).c=true ↔ g=true ∧ slots j := by
  unfold state code readout
  cases g <;> by_cases d : slots j <;> by_cases r : j%40=39 <;> simp [d,r,datum]

theorem event (g : Bool) (j : Nat) :
    (state g j).a=true ↔ g=true ∧ j%40=39 := by
  unfold state code readout
  cases g <;> by_cases d : slots j <;> by_cases r : j%40=39
  all_goals simp [d,r,datum]
  all_goals unfold slots at d;omega

theorem voice (g : Bool) (P : Word) (j : Nat) :
    (state g j).c=true ↔ g=true ∧ Track.High (Track.Latch.seed P) j := by
  rw [raw,Track.Latch.high_iff]
  rfl

end Rule30.Copper.Peal
