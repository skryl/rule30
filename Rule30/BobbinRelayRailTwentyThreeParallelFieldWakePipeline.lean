import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeLaunch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A finite arithmetic program feeds the contact. One final hold
sets its carry high whatever the old bit was. The passive receiver
and its complementary mask both use the same continuation, with
no arithmetic result supplied in the initialization.
-/

namespace Field.Wake.Pipeline
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Machine Machine.Finite

def mount (test : Bool) := beforeStep true true .hold (mode test (bridge stock))
def setup (p : Script) (c test : Bool) :=
  Rec.concat (Field.head c).testBit 16 (Machine.Finite.emit p (mount test))

def time (p : Script) := cost p+540
def port (p : Script) := 16+widthOf p+800
def value (p : Script) (c : Bool) := (evaluate p ⟨c,0⟩).pulses
def rowAt (p : Script) (c test : Bool) := steps (setup p c test) (time p)
def fire (p : Script) (c test : Bool) := (value p c==0) ^^ test

variable (p : Script) (c test : Bool)

theorem stage (l : valid p ⟨c,0⟩) :
    Running (rowAt p c test) (port p) (value p c) true ∧
    drop (rowAt p c test) (port p)=mode test (bridge stock) := by
  have t : Window (setup p c test) 0 (14+2) (Field.head c).testBit := by
    intro i h
    rw [Nat.zero_add]
    exact if_pos h
  have h : Running (setup p c test) 16 0 c := by
    refine ⟨rfl,⟨Live.fits_ok t ?_⟩⟩
    cases c <;> decide +kernel
  obtain ⟨u,g⟩ := Machine.Finite.execute p ⟨c,0⟩ (s:=mount test) (by decide) h (Rec.tail _ _ _) l
  have y := afterStep (op:=.hold) (a:=true) (b:=true) (s:=mode test (bridge stock))
    (by omega) u g (by simp [Legal])
  have a (v : Bool) : Parallel.carry v true true=true := by cases v <;> rfl
  rw [a,←steps_add] at y
  exact y

private theorem identical {s t : Tape} {k : Nat} (a : ∀j<k,s j=t j) :
    ∀j<widthOf p+k,Machine.Finite.emit p s j=Machine.Finite.emit p t j := by
  induction p with
  | nil => simpa [widthOf,Machine.Finite.emit] using a
  | cons o p ih =>
    rw [widthOf,Nat.add_assoc,Machine.Finite.emit,Machine.Finite.emit]
    exact o.locality ih

theorem prefixEq : ∀j<port p,rowAt p c false j=rowAt p c true j := by
  apply Machine.Fixed.tickSame
  have q : ∀j<0,mode false (bridge stock) j=mode true (bridge stock) j := by omega
  have d : ∀j<800,mount false j=mount true j :=
    (Machine.Op.digit true true .hold).locality q
  rw [port,Nat.add_assoc]
  exact Machine.localJoin _ _ (identical p d)

theorem contact (l : valid p ⟨c,0⟩) :
    steps (setup p c test) (time p+9)=set (rowAt p c false) (port p) (fire p c test) := by
  obtain ⟨h,d⟩ := stage p c false l
  rw [steps_add,fire]
  cases test
  · rw [Bool.xor_false]
    exact (unedited (s:=reserve 5 (bridge stock)) h d).symm
  rw [Bool.xor_true]
  exact concentrate (s:=reserve 5 (bridge stock)) (by unfold port;omega) h
    (prefixEq p c) d (stage p c true l).2

theorem pin (l : valid p ⟨c,0⟩) :
    Machine.sample (row (setup p c test)) (time p+9) (port p)=fire p c test := by
  rw [Machine.ordinary,contact p c test l,set,RingScan.replace,if_pos rfl]

theorem pair (l : valid p ⟨c,0⟩) :
    steps (setup p c true) (time p+9)=
      RingScan.replace (steps (setup p c false) (time p+9)) (port p) (!fire p c false) := by
  rw [contact p c true l,steps_add,fire,fire,Bool.xor_true,Bool.xor_false]
  rfl

end Field.Wake.Pipeline

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
