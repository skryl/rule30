import Rule30.BobbinRelayRailTwentyThreeParallelRelay
import Rule30.BobbinRelayRailTwinStageRaceRun
import Rule30.BobbinRelayRailTwinLiveBoot

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A restart with no constraint on the upstream computation. A strip
of seventeen raw rays reads a data bit, its inverse, or the absence
of a rising edge in the following tick. Four ticks later every mode
presents the exact launch for the 713-ray arithmetic records, with
a common tail chosen independently of the measured bits.
-/

namespace Socket
open Fifteen Branch Pick Short Twin Stage Race Growth
open Carry Shadow.Control Counter

inductive Mode where
  | direct | inverse | noRise
  deriving DecidableEq, Repr

def code : Mode → Nat
  | .direct => 0x1b53e
  | .inverse => 0x1b666
  | .noRise => 0x1b7b8

def value : Mode → Bool → Bool → Bool
  | .direct,a,_ => a
  | .inverse,a,_ => !a
  | .noRise,a,b => a || !b

def data (b : Bool) := (Pick.pulse.take 4).reverse ++ Turn.lead b

def clear (m : Mode) (p q r : Carry) :=
  let w := code m
  let u := Repeat.nextBits p w
  let v := Repeat.nextBits q u
  let t := Repeat.nextBits r v
  readEnd 15 w == hot && readEnd 15 u == cold && readEnd 15 v == hot &&
    free 15 (Range.pack t 15) (cold :: Turn.lead (value m p.bit q.bit))

theorem checked (m : Mode) (p q r : Carry) (h : p=warm → q=hot) :
    clear m p q r=true := by
  cases m <;> cases p <;> cases q <;> cases r <;> revert h <;> decide +kernel

variable {x s : Tape} {n : Nat} {m : Mode}

theorem transfer (w : Window x (n+2) 17 (code m).testBit) :
    Future x (n+19) (data (value m (x (n+1)) (push x (n+1)))) := by
  have h : state (push x) (n+2)=warm → state (push (push x)) (n+2)=hot := by
    rw [Growth.decode,Growth.decode]
    cases n with
    | zero =>
      simp only [push]
      cases x 0 <;> cases x 1 <;> decide
    | succ n =>
      rw [push]
      cases x (n+1) <;> cases x (n+2) <;> cases x n <;> cases push x (n+1) <;> decide
  have e := checked m _ _ (state (push (push (push x))) (n+2)) h
  have b (x : Tape) : (state (push x) (n+2)).bit=x (n+1) :=
    congrFun (RingScan.recover x) (n+1)
  simp only [clear,Bool.and_eq_true,beq_iff_eq,b] at e
  apply future_cons.mpr
  refine ⟨(Twin.emit w).trans e.1.1.1,?_⟩
  apply future_cons.mpr
  refine ⟨(Twin.emit (Twin.move w)).trans e.1.1.2,?_⟩
  apply future_cons.mpr
  exact ⟨(Twin.emit (Twin.move (Twin.move w))).trans e.1.2,
    free_ok (Range.inside (Twin.move (Twin.move (Twin.move w)))) e.2⟩

def stock (m : Mode) (s : Tape) :=
  Rec.concat (code m).testBit 17 (Repeat.unscan (Pick.pulse.take 4) s)

theorem launch (d : drop x (n+2)=stock m s) :
    Primed (steps x 4) (n+19) Pick.pulse 0 (Turn.lead (value m (x (n+1)) (push x (n+1)))) ∧
      drop (steps x 4) (n+19)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  obtain ⟨h,f⟩ := Live.split (u:=Pick.pulse.take 4) (a:=Turn.lead _) (transfer w)
  refine ⟨⟨rfl,h,rfl,f⟩,?_⟩
  change trace (steps x 4) (n+19) 4=Pick.pulse.take 4 at h
  rw [Repeat.before,h,e,Repeat.packed]

end Socket

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
