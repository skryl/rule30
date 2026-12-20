import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadSwitchOp
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteDecisionPair

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A single unbounded natural register on a mixed physical program. Each successful instruction restores an arbitrary continuation. The Toffoli port takes a one-bit value. Both kinds of table accept every natural number.
-/

namespace Field.Write.Mixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit.Quad.Pulse (writeC)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch (op)

variable {x y s : Tape} {n i j k q t r : Nat} {b c d sub : Bool}

inductive Op where
  | unit (sub d : Bool)
  | short (zero : Bool)
  | table (f : Decision.Table)
  | gate (b c : Bool)

def Op.size : Op → Nat
  | .unit .. => 336
  | .short .. => 137
  | .table .. => 149
  | .gate .. => 248

def Op.ticks : Op → Nat
  | .unit .. => 228
  | .short .. => 92
  | .table .. => 102
  | .gate .. => 164

def Op.load : Op → Tape → Tape
  | .unit a b,s => Tally.block a b (reserve 19 s)
  | .short z,s => Resolve.load z s
  | .table f,s => Decision.load f s
  | .gate b c,s => op b c s

def Op.legal : Op → Nat → Prop
  | .unit a b,q => Tally.valid a b q
  | .gate ..,q => q<2
  | _,_ => True

def Op.apply : Op → Nat → Nat
  | .unit a b,q => Tally.change a b q
  | .short z,q => (if z then q==0 else !(q==0)).toNat
  | .table f,q => (f (Decision.classify q)).toNat
  | .gate b c,q => (writeC (Tally.word q) b c).toNat

theorem value (q : Nat) : 2*(q/2)+(Tally.word q).toNat=q := by
  cases e : Tally.word q <;> simp [Tally.word] at e ⊢ <;> omega

theorem bare (x : Tape) (n : Nat) (b : Bool) :
    Tally.Holds x n b.toNat ↔ Running x n 0 b := by
  cases b <;> rfl

theorem tiny (h : Tally.Holds x n q) (l : q<2) : Running x n 0 (Tally.word q) := by
  rw [Tally.Holds,Nat.div_eq_of_lt l] at h
  exact h

theorem Op.run (a : Op) (hn : 2≤n) (h : Tally.Holds x n q) (g : drop x n=a.load s)
    (l : a.legal q) :
    Tally.Holds (steps x a.ticks) (n+a.size) (a.apply q) ∧ drop (steps x a.ticks) (n+a.size)=s := by
  cases a with
  | unit sub d =>
    obtain ⟨u,w⟩ := Tally.advance (sub:=sub) (d:=d) (s:=reserve 19 s) hn h g l
    exact ⟨u,w.trans (Repeat.packed _ _)⟩
  | short z =>
    obtain ⟨u,w⟩ := Resolve.branch (pol:=z) (s:=s) hn h g
    rw [Resolve.mode,value] at u
    exact ⟨(bare _ _ _).mpr u,w⟩
  | table f =>
    obtain ⟨u,w⟩ := Decision.branch (f:=f) (s:=s) hn h g
    rw [value] at u
    exact ⟨(bare _ _ _).mpr u,w⟩
  | gate b c =>
    obtain ⟨_,u,w⟩ := Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.operate
      (b:=b) (c:=c) (s:=s) hn (tiny h l) g
    exact ⟨(bare _ _ _).mpr u,w⟩

end Field.Write.Mixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
