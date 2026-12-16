import Rule30.CyclicScanClipPlan

/-! The literal cyclic tag program 010, 100, 001. A single one among the first two positions swaps to the opposite position. A one in the third position generates a new 001. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

open CTS

def program : CTS.Program :=
  ⟨3,by decide,fun i => if i.val=0 then [false,true,false]
    else if i.val=1 then [true,false,false] else idle⟩
abbrev beginTape (v : List Bool) := CTS.initial program v
abbrev move (q : CTS.Config program) := iterateSource CTS.next q

def block (use a : Bool) := if use then letter a else idle
def gap : Nat → List Bool
  | 0 => []
  | m+1 => idle ++ gap m

def rest (m : Nat) (z : Bits) : Nat → List Bool
  | 0 => letter z.2 ++ gap m
  | 1 => gap m ++ letter z.2
  | i+2 => gap (m-i-1) ++ letter z.1 ++ letter z.2 ++ gap i

def queue (m : Nat) (z : Bits) (i : Nat) :=
  block (decide (i<2)) z.1 ++ rest m z i

def input (m : Nat) (z : Bits) := beginTape (letter z.1 ++ letter z.2 ++ gap m)
def current (m : Nat) (z : Bits) (i : Nat) := move (input m z) i

theorem joinSteps (q : CTS.Config program) (u v : Nat) :
    move q (u+v)=move (move q u) v := by
  induction u generalizing q with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih =>
    rw [Nat.succ_add]
    exact ih (CTS.next q)

theorem triple (use a : Bool) (v : List Bool) :
    move (beginTape (block use a++v)) 3=beginTape (v++block use (!a)) := by
  cases use <;> cases a <;>
    simp [move,iterateSource,beginTape,CTS.initial,CTS.next,program,block,letter,idle,List.append_assoc]

theorem shift (m : Nat) : gap m ++ idle = gap (m+1) := by
  induction m with
  | zero => simp [gap]
  | succ m ih => rw [gap,List.append_assoc,ih,←gap]

theorem spacer (z : Bits) (m i : Nat) (l : i<m) :
    queue m z (i+2)=gap (m-i) ++ letter z.1 ++ letter z.2 ++ gap i := by
  have q : m-i=m-i-1+1 := by omega
  rw [queue,rest,block,if_neg (by simp)]
  conv => rhs; rw [q,gap]
  simp [List.append_assoc]

theorem queueZero (m : Nat) (z : Bits) :
    queue m z (0%span m)=letter z.1 ++ letter z.2 ++ gap m := by
  simp [queue,rest,block,List.append_assoc]

end Rule30.CyclicScan.Clip
