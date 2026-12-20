import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowScript

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Move every debit to the end of the program. Initializing an operand changes only its own bare bit at tick two.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

def string (v : Assignment α) : Program α → Tape → Tape
  | [],s => s
  | a::p,s => a.op.raw (v a.key) (string v p s)

def back : Nat → Tape → Tape
  | 0,s => s
  | k+1,s => reserve 303 (back k s)

theorem move (v : Assignment α) (p : Program α) (s : Tape) :
    reserve 303 (string v p s)=string v p (reserve 303 s) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [string,string,Op.moveReserve,ih]

theorem flattenLoad (v : Assignment α) (p : Program α) (s : Tape) :
    load v p s=string v p (back p.length s) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [load,Op.stock,ih,move,string,List.length_cons,back]

def keyAt : Program α → Nat → Nat → Option α
  | [],_,_ => none
  | a::p,n,j => if j=n+985 then some a.key else keyAt p (n+5308) j

theorem bits (v v' : Assignment α) (p : Program α) (s : Tape) (e : Prefix w n) (j : Nat) :
    steps (w (string v p s)) 2 j=
      match keyAt p n j with
      | some k => v k
      | none => steps (w (string v' p s)) 2 j := by
  induction p generalizing n w with
  | nil => rfl
  | cons a p ih =>
    rw [string,string,keyAt,a.op.switch e (v a.key) (v' a.key),RingScan.replace]
    split
    · rfl
    exact ih (e.thenDo (a.op.size _))

theorem indexed (p : Program α) (n j : Nat) (h : j<p.length) :
    keyAt p n (n+5308*j+985)=some p[j].key := by
  induction p generalizing n j with
  | nil => contradiction
  | cons a p ih =>
    rw [keyAt]
    cases j with
    | zero => simp
    | succ j =>
      rw [if_neg (by omega),show n+5308*(j+1)+985=n+5308+5308*j+985 by omega,
        ih _ _ (by simpa using h)]
      rfl

def initial (a : Bool) : State := ⟨0,a⟩
def install (a : Bool) (v : Assignment α) (p : Program α) :=
  Machine.Fixed.supply 0 a (load v p (prefixTape [false] empty))

theorem firstBits (a : Bool) (v v' : Assignment α) (p : Program α) (j : Nat) :
    steps (install a v p) 2 j=
      match keyAt p 16 j with
      | some key => v key
      | none => steps (install a v' p) 2 j := by
  rw [install,install,flattenLoad,flattenLoad]
  exact bits v v' p _ (w:=Machine.Fixed.supply 0 a) (n:=16)
    (fixed (Field.head a).testBit 16) j

theorem pin (a : Bool) (v : Assignment α) (p : Program α) (j : Nat) (h : j<p.length) :
    steps (install a v p) 2 (16+5308*j+985)=v p[j].key := by
  simpa only [indexed p 16 j h] using firstBits a v v p (16+5308*j+985)

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
