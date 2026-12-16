import Rule30.PentaSpliceResult

/-! Carry a third case, already empty, alongside the two live
accumulators. The 18-bit shield does not install the wire. -/
namespace Rule30.Penta.Splice.Signal
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d : Bool} {s : Option Bool}

def before (b : Bool) : Option Bool → Five.State
  | none => if b then 1 else 2
  | some d => state d

def after : Option Bool → Five.State
  | none => 4
  | some c => if c then 3 else 2

def wire (b : Bool) : Option Bool → Bool
  | none => false
  | some d => b || d

def key (b c : Bool) :=
  (if b then 63785 else 6569) + (if c then 393216 else 131072)

def tail (b : Bool) := [if b then 140453 else 484843,140453,140453]
def keys (b c : Bool) := key b c :: tail b
def bundle (b c : Bool) (y : Row) := Dense.load (keys b c) y

theorem safe (b c : Bool) : Dense.safe (key b c)=true := by decide +revert +kernel

theorem guarded (b c : Bool) : (keys b c).all Dense.safe=true := by
  rw [keys,List.all_cons,safe]
  cases b <;> decide +kernel

def segment (b : Bool) : Op := ⟨13,18,key b false,10⟩

set_option maxHeartbeats 1200000 in
theorem guard (b : Bool) : (segment b).Safe := by
  constructor
  · exact Nat.le_of_lt (by change 10<13;decide)
  · change 18≤20;decide
  · change ∀i : Fin 4,∀j : Fin 256,(segment b).guard i.val j.val=true
    decide +revert +kernel

def short (b : Bool) (y : Row) := (segment b).load (Dense.load (tail b) y)
def west (b : Bool) (y : Row) : Row := fun i => short b y (i-2)
def deck (b : Bool) (y : Row) := (Dense.cmd (Five.code b)).load (west b y)

theorem arm (h : LeftEq (behind x) (short b y)) (k : x (-1)=c) :
    LeftEq x (bundle b c y) := by
  obtain ⟨a,t⟩ := readied (guard b) h
  have exactKey : (Dense.cmd (key b c)).Present x := by
    have f : Has (behind x) (-18) 18 (key b false) := a
    intro i l
    change i<19 at l
    change (key b c).testBit i=x (-19+i)
    by_cases u : i<18
    · have h' := f.replace (m:=18) (b:=key b c) (by decide)
        (by cases c <;> cases b <;> decide)
      rw [h' i u,behind,show (-18:Int)+i-1= -19+i by omega]
    rw [show i=18 by omega,show (-19:Int)+↑(18:Nat)= -1 by decide,k]
    cases b <;> cases c <;> decide
  have z := Dense.shielded (safe b c)
  have r := ready z (Dense.load (tail b) y)
  intro i l
  apply recover z (n:=(-i).toNat) exactKey r.1 _ i (by omega) l
  intro j _ v
  have q := t j v
  change run (fun i => x (i-1)) 13 (j+13-18)=_ at q
  rw [Recurrent.translate,show j+13-18-1=j+13-19 by omega] at q
  exact q.trans (r.2 j v).symm

end Rule30.Penta.Splice.Signal
