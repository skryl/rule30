import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialDegreeRise

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Arbitrarily many distinct input sites after a physical signed gate.
The ordinary periodic-board run has a common output date for each
width, with full mixed degree in all of its literal inputs.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Degree
open Rule30.Grid.Revisit.Visit

def endRay (k m : Nat) := Third.output quick k+2*m

def tail (m : Nat) (x : Tape) := fun j =>
  if j<2*m ∧ j%2=0 then x (2+j/2) else false

def chain (k m : Nat) (x : Tape) :=
  Rec.concat (Third.load quick k (x 0) (x 1) false) (Third.output quick k+1) (tail m x)

def board (k m : Nat) (x : Tape) := Quad.Pulse.Beat.Toggle.board (chain k m x)

theorem install (k m : Nat) (x : Tape) (j : Nat) :
    chain k m x j=if j=Wire.pos quick k then x 0 else
      if j=pin quick (k+1)+1 then x 1 else
      if j<Third.output quick k+1 then Third.load quick k false false false j
      else tail m x (j-(Third.output quick k+1)) := by
  have g := Wire.bounds quick k
  rw [chain,Rec.concat]
  by_cases l : j<Third.output quick k+1
  · rw [if_pos l,Third.form quick k (x 0) (x 1) false,if_pos l]
    by_cases w : j=Third.output quick k
    · subst j
      have h := Third.form quick k false false false (Third.output quick k)
      simp [show Third.output quick k≠Wire.pos quick k by unfold Third.output;omega,
        show Third.output quick k≠pin quick (k+1)+1 by unfold Third.output;omega] at h ⊢
      exact h
    rw [if_neg w]
  unfold Third.output at l ⊢
  simp [l,show j≠Wire.pos quick k by omega,show j≠pin quick (k+1)+1 by omega]

theorem blank (k m : Nat) (x : Tape) (j : Nat) (l : endRay k m<j) : chain k m x j=false := by
  unfold endRay at l
  simp [chain,Rec.concat,tail,show ¬j<Third.output quick k+1 by omega,
    show ¬j-(Third.output quick k+1)<2*m by omega]

theorem addPin (k : Nat) (d : i<m) : literal (chain k m) (2+i) (Third.output quick k+2*i+1) := by
  intro x
  dsimp only
  constructor
  · intro j hj
    rw [chain,chain,Rec.concat,Rec.concat]
    by_cases l : j<Third.output quick k+1
    · simp [l,RingScan.replace,show 0≠2+i by omega,show 1≠2+i by omega]
    simp [l,tail,RingScan.replace,show 2+(j-(Third.output quick k+1))/2≠2+i by omega]
  simp [chain,Rec.concat,tail,RingScan.replace,show ¬Third.output quick k+2*i+1<Third.output quick k+1 by omega,
    show Third.output quick k+2*i+1-(Third.output quick k+1)=2*i by omega,d]

theorem base (k m l : Nat) (x : Tape) :
    sample (chain k m) (Third.due quick k l) (Third.output quick k) x=
      Third.result quick k (x 0) (x 1) false := by
  have e : ∀j<Third.output quick k+1,chain k m x j=Third.load quick k (x 0) (x 1) false j :=
    fun _ h=>if_pos h
  rw [sample,equation]
  have g := fillLocalMany e (Quad.Pulse.Beat.Toggle.strip (Third.due quick k l))
    _ (Nat.lt_succ_self _)
  refine g.trans ?_
  rw [←equation]
  exact Third.physical k l _ _ _

theorem initial (k m l : Nat) :
    coeff (chain k m) 2 (Third.due quick k l) (Third.output quick k)=true := by
  simp only [coeff,parity,base,RingScan.replace]
  have h (a b : Bool) :
      Third.result quick k a b false = Third.table quick k a b := by
    rw [Third.result,←Third.algebra _ (Third.product _ _),Bool.xor_false]
  simp only [h,←Bool.xor_assoc]
  exact Third.product quick k

theorem physical (k m l : Nat) :
    ∃t,Third.due quick k l≤t ∧ t≤Third.due quick k l+m ∧
      parity (2+m) (fun x=>Rule30.run (board k m x) t (-↑(endRay k m)+↑t)) empty=true := by
  exact extend (fun _ h => addPin k h) (by decide) (initial k m l)

end Degree

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
