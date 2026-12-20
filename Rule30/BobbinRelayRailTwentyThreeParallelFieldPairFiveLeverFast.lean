import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverBoolean

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Keep track of the elapsed number of pulses D. After each command
clear an arbitrary incoming carry history through 12D+696 passive
tiles. The initial sites in that interval can now depend only on
that command. The next prehistory is canonical.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

namespace Fast

def pads (D : Nat) := 3*D+174
def advance (D : Nat) := 10*D+580
def size (D : Nat) := 1062+56*pads D
def ticks (D : Nat) := 696+36*pads D
def link (D : Nat) (b : Bool) (s : Tape) := triple b (pause (pads D) s)

theorem issue (D : Nat) (hn : 2≤n) (h : LiveState x n j) (d : drop x n=link D b s) :
    LiveState (steps x (ticks D)) (n+size D) (update b j) ∧
    drop (steps x (ticks D)) (n+size D)=s := by
  rw [link] at d
  obtain ⟨r,e⟩ := tripleRun hn h d
  rw [ticks,steps_add,size,←Nat.add_assoc]
  exact idle _ (by omega) r e

theorem localStock (D : Nat) (b : Bool) (s t : Tape) :
    ∀i<size D,reserve D (link D b s) i=reserve D (link D b t) i := by
  apply unscanAgree _ (stack D)
  apply beforeTriple (k:=56*pads D)
  intro i l
  exact Field.early _ _ _ _ (by rw [spaceWidth];exact l)

theorem joinUnscan (u v : Trace) (s : Tape) :
    Repeat.unscan v (Repeat.unscan u s)=Repeat.unscan (u++v) s := by
  induction u generalizing s with
  | nil => rfl
  | cons p u ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]

theorem reset (D : Nat) (b : Bool) (s : Tape) :
    drop (reserve D (link D b s)) (size D)=reserve (advance D) s := by
  obtain ⟨u,l,f⟩ := profile b (pause (pads D) s)
  obtain ⟨v,r,g⟩ := beyond (stack D) (link D b s) 1062
  rw [stack,train_size] at r
  have m : (u++v).length=12*(D+58) := by rw [List.length_append];omega
  have a : (u++v).length≤4*pads D := by unfold pads;omega
  rw [size,Rec.split,reserve,g,link,f,joinUnscan,pause,space,show 56*pads D=14*(4*pads D) by omega,
    wash (u++v) _ _ (D+58) m a]
  change reserve (D+58) (reserve (3*pads D) s)=_
  rw [sameReserve,show D+58+3*pads D=advance D by unfold pads advance;omega]

theorem front (D : Nat) (s : Tape) : reserve D s 0=s 0 := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [Nat.add_comm,←sameReserve]
    have q (b : Bool) : reserve 1 (fun _ => b) 0=b := by decide +revert +kernel
    have t := unscanAgree (s:=reserve D s) (v:=fun _ => s 0) (k:=1)
      (fun i l => by rw [show i=0 by omega];exact ih) (stack 1) 0 (by decide)
    exact t.trans (q _)

theorem entry (D : Nat) (b : Bool) (s : Tape) :
    reserve D (triple b s) 0=b := by rw [front,triplePin,if_pos rfl]

end Fast

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
