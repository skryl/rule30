import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverPad

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A padded triple carries one command bit at its first raw ray. All other cells through the finite remaining width are independent of that bit. The next command region can therefore be placed literally in the time-zero row.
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

def cells (k : Nat) := 1062+56*repeatCount k
def delay (k : Nat) := 696+36*repeatCount k
def packet (k : Nat) (b : Bool) (s : Tape) := triple b (pause (repeatCount k) s)

theorem deliver (k : Nat) (hn : 2≤n) (h : LiveState x n j) (d : drop x n=packet k b s) :
    LiveState (steps x (delay k)) (n+cells k) (update b j) ∧
    drop (steps x (delay k)) (n+cells k)=s := by
  rw [packet] at d
  obtain ⟨r,e⟩ := tripleRun hn h d
  rw [delay,steps_add,cells,←Nat.add_assoc]
  exact idle _ (by omega) r e

theorem pin (k : Nat) (b : Bool) (s : Tape) (i : Nat) :
    packet k b s i=if i=0 then b else packet k false s i := triplePin b _ i

theorem fixed (k : Nat) (b : Bool) (s t : Tape) :
    ∀i<cells k,packet k b s i=packet k b t i := by
  apply beforeTriple (k:=56*repeatCount k)
  intro i l
  exact Field.early _ _ _ _ (by rw [spaceWidth];exact l)

theorem sameReserve (k m : Nat) (s : Tape) :
    reserve k (reserve m s)=reserve (k+m) s := by
  have f : fillTrace (stack (k+m)) (reserve k (reserve m s))=s := by
    rw [Nat.add_comm,stack,append_train,fill_append]
    change fillTrace (stack m) (fillTrace (stack k) (reserve k (reserve m s)))=s
    rw [reserve,Repeat.packed,reserve,Repeat.packed]
  exact (Repeat.unpacked (stack (k+m)) _).symm.trans
    (congrArg (Repeat.unscan (stack (k+m))) f)

theorem literal (k : Nat) (b : Bool) (s : Tape) :
    ∀i<k,drop (packet k b s) (cells k) i=s i := by
  obtain ⟨u,l,f⟩ := profile b (pause (repeatCount k) s)
  obtain ⟨m,v⟩ := enough k
  rw [packet,cells,Rec.split,f,pause,space,show 56*repeatCount k=14*(4*repeatCount k) by omega,
    wash u _ _ 58 l (by omega)]
  change ∀i<k,reserve 58 (reserve (3*repeatCount k) s) i=s i
  rw [sameReserve]
  exact reverse _ _ _ v

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
