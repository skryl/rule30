import Rule30.BobbinRelayRailTwentyThreeParallelRippleExterior

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The carry from the 47-cell prefix passes through the rising-edge
receiver and a 713-cell speed stage. Its output is the input bit
of the first ripple tile. The additional arithmetic uses no readout
or intervention.
-/

namespace Ripple
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def amplifier (s : Tape) :=
  Rec.concat Race.plus 713 (Repeat.unscan (train Pick.pulse [] 33) s)

def input (c a b : Bool) (p : Program) :=
  Socket.seed c a b (amplifier (compile p tail))

theorem shared (c a b : Bool) (p : Program) :
    drop (input c a b p) 47=Socket.stock .noRise (amplifier (compile p tail)) :=
  Socket.same _ _ _ _

theorem periodic (c a b : Bool) (p : Program) :
    drop (input c a b p) (10757+260*p.length)=wave 0x9609d := by
  have h := clear (k:=0) (exterior p) (train Pick.pulse [] 33)
  rw [train_len,List.length_nil,Nat.add_zero] at h
  have d : drop (amplifier (compile p tail)) (713+(260*p.length+9900))=wave (wheel 495).1 := by
    rw [amplifier,Rec.split,Rec.tail]
    exact h
  have z := clear d (Pick.pulse.take 4)
  rw [show 10757+260*p.length=47+(17+(713+(260*p.length+9900)+80)) by omega,
     Rec.split,shared,Socket.stock,Rec.split,Rec.tail]
  exact z

variable {x s : Tape} {c : Bool}

theorem speed (h : Primed x 64 Pick.pulse 0 (Turn.lead (!c)))
    (d : drop x 64=amplifier s) :
    steps x 495 776=c ∧ drop (steps x 495) 777=s := by
  have g := Race.one (p:=true) (i:=0) (n:=64) (by decide) h d
  have z := AndWave.exactFront g.1
  have le : 33≤0+Race.gain true (!c) := by cases c <;> decide
  have e := forward_sample (n:=776) z le
  rw [run_eq,show (33 != 0+Race.gain true (!c))=c by cases c <;> rfl] at e
  have u := Renew.prefixTrain z le
  refine ⟨e,?_⟩
  change trace (steps x 495) 777 495=train Pick.pulse [] 33 at u
  rw [Repeat.before,u,g.2,Repeat.packed]

theorem entry (c a b : Bool) (p : Program) :
    steps (input c a b p) 499 776=Parallel.carry c a b ∧
    drop (steps (input c a b p) 499) 777=compile p tail := by
  obtain ⟨h,d⟩ := Socket.result c a b (amplifier (compile p tail))
  rw [show 499=4+495 by decide,steps_add]
  exact speed h d

theorem diagnostic (a v : Bool) (p : Program) :
    let y := RingScan.replace (push (input false a a p)) 46 v
    steps y 498 776=v ∧ drop (steps y 498) 777=compile p tail := by
  obtain ⟨h,d⟩ := Socket.trial a v (amplifier (compile p tail))
  dsimp only
  rw [show 498=3+495 by decide,steps_add]
  exact speed h d

def received (x : Tape) (j : Nat) :=
  Rule30.run (row x) (499+12*j) (-277-8*↑j)

theorem actual (x : Tape) (j : Nat) :
    received x j=endBit (steps x 499) 776 j := by
  rw [endBit,←steps_add,←run_eq,received]
  simp only [atTime,Cascade.frame,Int.zero_add]
  congr 1
  omega

theorem compose (c a b : Bool) (p : Program) :
    let x := input c a b p
    c.toNat+a.toNat+b.toNat+2*(number Prod.fst p+number Prod.snd p)=
    (Rule30.run (row x) 7 (-29)).toNat+2*samples (row x) 499 776 p.length+
      2^(p.length+1)*(received x p.length).toNat := by
  dsimp only
  have h : Rule30.run (row (input c a b p)) 7 (-29)=sum c a b := by
    have g := Socket.total c a b (amplifier (compile p tail))
    rw [←run_eq] at g
    exact g
  obtain ⟨v,d⟩ := entry c a b p
  have z := (run (n:=776) (by decide) d).1
  rw [v] at z
  rw [h,actual,observe,Nat.pow_succ,Nat.mul_comm (2^p.length),Nat.mul_assoc 2]
  have e := equation c a b
  omega

theorem onward (c a b : Bool) (p : Program) (j : Nat) :
    received (input c a b p) (p.length+j)=received (input c a b p) p.length := by
  have d := (run (n:=776) (by decide) (entry c a b p).2).2
  have q := (forever (by omega) d j).1
  rw [actual,actual,endBit,Nat.mul_add,steps_add,Nat.mul_add,←Nat.add_assoc]
  exact q

end Ripple

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
