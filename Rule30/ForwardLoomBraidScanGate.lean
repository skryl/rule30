import Rule30.ForwardLoomBraidTrioExit

/-! A seven-cell station. Read A,B,C at offsets 6,3,0. A scan emits
the elementary Rule 110 result and shifts. Feed stores that result as
the next high bit. Count preserves two bits on a zero pin stream. -/
namespace Rule30.ForwardLoom.Braid.Scan
open Routing (Op)
open Packet (Has agree evolve)
open Plan.Packed (join)
open Trio (flat free laneRun append choices broadcast after reflect)

inductive Mode where
  | scan | feed | count | half
  deriving DecidableEq, Repr

def command : Mode → Nat
  | .scan => 7234849
  | .feed => 8124574
  | .count => 10231380
  | .half => 10180782

def guardWord (m : Mode) (s : Bool) := (if m = .half then 54 else 59 : Nat) ^^^ s.toNat

def gate (m : Mode) (s : Bool) : Op := ⟨15,24,command m ^^^ s.toNat,12⟩
def stored (a b c : Bool) := 64*a.toNat+8*b.toNat+c.toNat
def Holds (x : Row) (a b c : Bool) := Has x 0 7 (stored a b c)

def rule110 (a b c : Bool) := (110:Nat).testBit (4*a.toNat+2*b.toNat+c.toNat)
def high : Mode → Bool → Bool → Bool → Bool
  | .scan,_,b,_ => b
  | .feed,a,b,c => rule110 a b c
  | .count,a,b,c => if c then a && !b else a ^^ b
  | .half,a,b,c => !a || (b && c)
def low : Mode → Bool → Bool → Bool → Bool
  | .scan,_,_,c => c
  | .feed,_,_,c => c
  | .count,_,b,c => c || !b
  | .half,_,b,c => b && !c

def guardCheck (q : Nat) := agree (64*6)
  (laneRun 64 (join 64 24 (flat 64 q 24) (free 64 6)) 12)
  (flat 64 (evolve q 12) 6)

def shiftCheck (q x y : Nat) := agree (64*7)
  (laneRun 64 (join 64 24 (flat 64 q 24) (join 64 7 (flat 64 x 7) (free 64 6))) 15)
  (flat 64 y 7)

theorem guarded {q : Nat} (h : guardCheck q=true) (a : Fin 1) (b : Fin 64) :
    (Op.mk 15 24 q 12).guard a.val b.val=true := by
  have u : agree 6 (evolve (join 1 24 q b.val) 12) (evolve q 12)=true :=
    reflect b.isLt (after (append b.isLt (broadcast b.isLt) (choices b.isLt (k:=6))) 12) h
  have z (v : Nat) : join 1 0 a.val v=v := by simp [join,Rule30.Plan.Packed.ones]
  change agree 6 (evolve (join 1 0 a.val (join 1 24 q b.val)) 12)
    (evolve (join 1 0 a.val q) 12)=true
  rwa [z,z]

theorem checked {q x y : Nat} (h : shiftCheck q x y=true) (b : Fin 64) :
    Relay.test (Op.mk 15 24 q 12) 7 7 x y b.val=true := by
  exact reflect b.isLt (after (append b.isLt (broadcast b.isLt (n:=24) (x:=q))
    (append b.isLt (broadcast b.isLt (n:=7) (x:=x)) (choices b.isLt (k:=6)))) 15) h

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem safe (m : Mode) (s : Bool) : (gate m s).Safe := by
  have h : ∀v : Bool,guardCheck (command m ^^^ v.toNat)=true := by
    cases m <;> decide +kernel
  exact ⟨by change 12≤15;decide,by change 24≤24;decide,guarded (h s)⟩

theorem passes (m : Mode) (s a b c : Bool) : ∀e : Fin 64,
    Relay.test (gate m s) 7 7 (stored a b c)
      (stored (high m a b c) (low m a b c) s) e.val=true := by
  have h : ∀v i j k : Bool,shiftCheck (command m ^^^ v.toNat) (stored i j k)
      (stored (high m i j k) (low m i j k) v)=true := by cases m <;> decide +kernel
  exact checked (h s a b c)

theorem emits : ∀s a b c : Bool,∀e : Fin 16,
    (evolve (join 1 24 (gate .scan s).bits (join 1 7 (stored a b c) e.val)) 11).testBit 12=
      rule110 a b c := by decide +kernel

theorem boundary (m : Mode) : ∀s : Bool,∀e : Fin 64,
    agree 6 (evolve (join 1 24 (gate m s).bits e.val) 12) (guardWord m s)=true := by
  cases m <;> decide +kernel

end Rule30.ForwardLoom.Braid.Scan
