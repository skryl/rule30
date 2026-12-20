import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Forward two-bit rotation and a mixed-radix permutation of all six usable counts. A selector input can complement the bit as it moves.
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

namespace Half

def inc (keep : Bool) : Op :=
  ⟨fun p => if p.1 != p.2 then 2 else 1,
   fun p => keep && (p.1 != p.2)⟩

def addBit (i : Nat) (b : Bool) := odd i != b
def swapped (i : Nat) (b : Bool) := i/2+2*(addBit i b).toNat
def rotate (i : Nat) (b : Bool) := i/2+3*(addBit i b).toNat

def exchange (b : Bool) (s : Tape) :=
  load ((inc true).stock b ((inc false).stock false s))
def select (b : Bool) (s : Tape) :=
  load ((inc true).stock b ((inc true).stock false ((inc false).stock false s)))

theorem plus (keep a : Bool) (hn : 2≤n) (h : Running x n i b)
    (d : drop x n=(inc keep).stock a s) :
    Running (steps x 3636) (n+5308) (i+(b != a).toNat) (keep && (b != a)) ∧
      drop (steps x 3636) (n+5308)=s := by
  have e : (inc keep).allowed i b a := by
    cases a <;> cases b <;> simp [inc,Op.allowed]
  have u := (inc keep).step hn h d e
  have q : (inc keep).update i b a=i+(b != a).toNat := by
    cases a <;> cases b <;> simp [inc,Op.update] <;> omega
  rw [q] at u
  exact u

theorem swap (hi : i≤3) (hn : 2≤n) (h : Running x n i false)
    (d : drop x n=exchange b s) :
    Running (steps x 7679) (n+11202) (swapped i b) false ∧
      drop (steps x 7679) (n+11202)=s := by
  rw [exchange] at d
  obtain ⟨u,t⟩ := run (by omega) hn h d
  obtain ⟨a,c⟩ := plus true b (by omega) u t
  have v := plus false false (by omega) a c
  rw [←steps_add,←steps_add] at v
  have g : ((true && (odd i != b)) != false)=addBit i b := by simp [addBit]
  rw [g,show i/2+(odd i != b).toNat+(addBit i b).toNat=swapped i b by
      unfold swapped addBit;omega] at v
  exact v

theorem turn (hi : i≤5) (hn : 2≤n) (h : Running x n i false)
    (d : drop x n=select b s) :
    Running (steps x 11315) (n+16510) (rotate i b) false ∧
      drop (steps x 11315) (n+16510)=s := by
  rw [select] at d
  obtain ⟨u,t⟩ := run hi hn h d
  obtain ⟨a,c⟩ := plus true b (by omega) u t
  obtain ⟨e,f⟩ := plus true false (by omega) a c
  have v := plus false false (by omega) e f
  rw [←steps_add,←steps_add,←steps_add] at v
  have g : ((true && (odd i != b)) != false)=addBit i b := by simp [addBit]
  rw [g,show ((true && addBit i b) != false)=addBit i b by simp,
    show i/2+(odd i != b).toNat+(addBit i b).toNat+(addBit i b).toNat=rotate i b by
      unfold rotate addBit;omega] at v
  exact v

theorem swapBits (a c b : Bool) :
    swapped (2*a.toNat+c.toNat) b=2*(c != b).toNat+a.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

theorem rotateBits (hi : i≤5) : rotate i b≤5 := by
  unfold rotate
  cases addBit i b <;> simp <;> omega

end Half

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
