import Rule30.BobbinRelayRailTwentyThreeParallelFieldWritePin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The receiver is writable at every positive visit and on the
final visit. Arbitrary assignments here describe interventions.
The ordinary orbit retains its pin through every visit. No
extra input is used by that ordinary run.
-/

namespace Field.Write
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def Armed (y : Tape) (n i : Nat) (c d : Bool) (s : Tape) :=
  ∃x, y=steps x 8 ∧ Running x n i c ∧ drop x n=slot d s

theorem Armed.read (h : Armed y n i c d s) : y (n+17)=(!d) := by
  obtain ⟨x,rfl,g,p⟩ := h
  exact pin (s:=prefixTape suffix s) g p

theorem Armed.write (hn : 2≤n) (h : Armed y n i c d s) (b : Bool) :
    Armed (RingScan.replace y (n+17) (!b)) n i c b s := by
  obtain ⟨x,rfl,g,p⟩ := h
  let z := Rec.concat x n (slot b s)
  have a : ∀j<n,x j=z j := fun _ l => (if_pos l).symm
  have r : drop z n=slot b s := Rec.tail _ _ _
  exact ⟨z,(pair (d:=d) (b:=b) (s:=prefixTape suffix s) hn g a p r).symm,
    Machine.Fixed.localState hn g a,r⟩

theorem Armed.wait (h : Armed y n i c d s) (l : j≤i) :
    Armed (steps y (12*j)) n (i-j) c d (fillTrace (stack j) s) := by
  obtain ⟨x,rfl,g,p⟩ := h
  rw [show i=j+(i-j) by omega] at g
  refine ⟨_,?_,g.delay,?_⟩
  · rw [←steps_add,←steps_add,Nat.add_comm]
  · rw [Repeat.before,show trace _ _ _=stack j from g.pulses.split.1,p,shift]

theorem Armed.drain (hn : 2≤n) (h : Armed y n i c d s) :
    Running (steps y 88) (n+152) (i+(plus d c).toNat) c ∧
    drop (steps y 88) (n+152)=fillTrace (stack 8) s := by
  obtain ⟨x,rfl,g,p⟩ := h
  rw [←steps_add]
  exact advance hn g p

def trials (x : Tape) (n : Nat) : List Bool → Tape
  | [] => x
  | b::r => trials (steps (RingScan.replace x (n+17) (!b)) 12) n r

def finalBit (d : Bool) : List Bool → Bool
  | [] => d
  | b::r => finalBit b r

theorem Armed.many (hn : 2≤n) (h : Armed y n i c d s) (a : Stable s)
    (w : List Bool) (l : w.length≤i) :
    Armed (trials y n w) n (i-w.length) c (finalBit d w) s := by
  induction w generalizing y i d with
  | nil => exact h
  | cons b w ih =>
    rw [List.length_cons] at l
    have u := (Armed.write hn h b).wait (j:=1) (by omega)
    rw [stack,cycle a] at u
    rw [trials,finalBit,List.length_cons,show i-(w.length+1)=i-1-w.length by omega]
    exact ih u (by omega)

end Field.Write

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
