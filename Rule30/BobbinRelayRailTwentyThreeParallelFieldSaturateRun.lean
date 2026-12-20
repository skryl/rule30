import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturatePlate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A saturated subtraction. The count is the number of complete
pulses before a high carry followed by the underflow signal.
If the input was zero only the underflow signal remains. The
common outgoing stock starts with the two bits false and true.
Every raw bit after those two is unrestricted.
-/

namespace Field.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

structure Level (x : Tape) (n i : Nat) : Prop where
  pulses : Distance x n (i-1)
  mark : Mark (steps x (12*(i-1))) n (if i=0 then under else result)

def install (s : Tape) := prefixTape gate (reserve 17 s)

variable {x s : Tape} {n i j : Nat} {c : Bool}

theorem before (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=prefixTape gate s) :
    Level x (n+292) (i+16+1) := by
  have t : drop (steps x (12*i)) n=prefixTape gate (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet (plate c) hn h.mark t
  have u : Distance x (n+width gate) (i+16) := by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,across h.pulses t,Nat.add_comm i 16,append_train]
  refine ⟨u,?_⟩
  simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,if_false,Nat.mul_add,steps_add]
  exact y

theorem Level.delay (h : Level x n (j+i+1)) : Level (steps x (12*j)) n (i+1) := by
  have t := h.mark
  refine ⟨h.pulses.split.2,?_⟩
  rw [←steps_add,←Nat.mul_add]
  exact t

theorem Level.next (h : Level x n (i+1)) (d : drop x n=s) (v : Open s) :
    Level (steps x 12) n i ∧ drop (steps x 12) n=fillTrace history s := by
  cases i with
  | zero =>
    have m : Future x n ((register true).reverse.reverse++under) := h.mark.future
    obtain ⟨a,b⟩ := Live.split m
    have e : (register true).reverse.length=12 := rfl
    rw [At,e] at a
    rw [e] at b
    refine ⟨⟨rfl,⟨b⟩⟩,?_⟩
    rw [Repeat.before,a,d,same v]
  | succ i =>
    rw [show i+1+1=1+i+1 by omega] at h
    refine ⟨h.delay,?_⟩
    have u : Distance x n (1+i) := h.pulses
    have g : trace (steps x 12) n 12=history := u.split.1
    rw [Repeat.before,g,d]

theorem subtract (hn : 2≤n) (h : Running x n i c) (d : drop x n=install s) (v : Open s) :
    Level (steps x 204) (n+292) i ∧ drop (steps x 204) (n+292)=s := by
  have p := before (s:=reserve 17 s) hn h d
  have z : drop x (n+292)=reserve 17 s := endStock (w:=gate) d
  have y : Level x (n+292) (16+i+1) := by rw [Nat.add_comm 16 i];exact p
  have g : Distance x (n+292) (16+i) := y.pulses
  have u : drop (steps x 192) (n+292)=reserve 1 s := by
    have e : trace (steps x 192) (n+292) 192=stack 16 := g.split.1
    rw [Repeat.before,e,z]
    have a := Repeat.packed (stack 17) s
    rw [show stack 17=history++stack 16 by rfl,fill_append] at a
    rw [←Repeat.unpacked history (fillTrace (stack 16) (reserve 17 s))]
    exact congrArg (Repeat.unscan history) a
  have f := y.delay.next u (reserveOpen 1 v)
  rw [show 204=192+12 by decide,steps_add]
  exact ⟨f.1,f.2.trans (Repeat.packed history _)⟩

end Field.Saturate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
