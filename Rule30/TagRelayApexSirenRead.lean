import Rule30.TagRelayApexSirenPacket
import Rule30.TagRelayApexSirenSource

/-! A common periodic exterior and literal readings of the compiled head,
the pending flag and the transmitted four cells. The incoming bits are
measured on the received message, before the landing consumes it. -/
namespace Rule30.TagRelay.Apex.Siren
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Siren (flag encode after)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Fir (view)
set_option maxHeartbeats 1600000

def choose (w : Word) : Nibble :=
  (Source.seeds.find? (fun i => Source.input i == w)).getD empty

theorem encoding : ∃e : Encoding,∀i : Nibble,i∈Source.seeds → Prepared (e.row (Source.input i)) i := by
  obtain ⟨e,h⟩ := (repeats 1).encoding (by decide) choose
  refine ⟨e,fun i a => ?_⟩
  have g := h (Source.input i)
  have b : ∀j : Nibble,j∈Source.seeds → choose (Source.input j)=j := by decide +kernel
  rwa [b _ a] at g

def reading (x : Row) : Nat → Bool := fun j => if j<38 then x (165+↑j) else false
def sample (x : Row) (n : Nat) := reading (run x (visit*n+16992))
def expected (i : Nibble) := fun j => if j<38 then (message i).testBit j else false

/-- Presence and four fixed literal taps. The first source bit is site 180. -/
def head (q : Nat → Bool) : Word :=
  if q 7 && q 18 then [] else [q 15,q 9,q 22,q 34]

/-- The whole appendant read on the same row. No lookahead or feedback
to the physical program is used by this observer. -/
def appendant (q : Nat → Bool) : Word :=
  if q 9 then flag++flag
  else if q 7 && !q 16 && !q 18 then encode [true,false]
  else if q 15 then flag else []

variable {i : Nibble} {x y : Row}

theorem received (g : Ready x (step.issue spins y) i) :
    LeftEq (view (run x 16992) 165) (Land.supply (carry spins y)) ∧
    Has (view (run x 16992) 165) 0 38 (message i) := by
  have h := message_at (y:=Land.supply (carry spins y)) g (far spins)
  rwa [show 3522+10*distance spins=16992 by decide,
    show (distance spins:Int)-1182=165 by decide] at h

theorem values (g : Ready x (step.issue spins y) i) :
    reading (run x 16992)=expected i := by
  funext j
  rw [reading,expected]
  split
  · have a := (received g).2 _ ‹j<38›
    rw [view,Int.zero_add] at a
    exact a.symm
  rfl

theorem samples (g : Prepared x i) (n : Nat) :
    sample x n=expected (position i n) := by
  rw [sample,run_add]
  exact values (launch (ready g n))

theorem tables (i : Nibble) (h : i∈labels) :
    head (expected i)=Source.consumed i ∧
    appendant (expected i)=Source.emitted i ∧
    (expected i 28=true ↔ i=queued) ∧
    (Source.consumed i=flag ↔ i=5) ∧
    expected i 15=(Source.consumed i).head?.getD false := by decide +revert +kernel

theorem stored {c : Source.Config} (g : Source.Holds i c) :
    i=queued ↔ c.tape=encode [false] ++ flag := by
  cases g with
  | endAt c e => rw [e];decide
  | flags j n =>
    constructor
    · intro h;exact False.elim ((by decide : (5:Nibble)≠queued) h)
    intro h
    have a := congrArg (List.take 4) h
    exact False.elim ((by decide : flag≠encode [false]) a)
  | _ => decide +kernel

theorem read (g : Prepared x i) (h : i∈Source.seeds) (n : Nat) :
    head (sample x n)=(Source.current i n).tape.take 4 ∧
    (Source.current i (n+1)).tape=(Source.current i n).tape.drop 4 ++ appendant (sample x n) ∧
    (run x (visit*n+16992) 193=true ↔ (Source.current i n).tape=encode [false] ++ flag) ∧
    run x (visit*n+16992) 180=(Source.current i n).tape.head?.getD false := by
  have a := Source.invariant h n
  obtain ⟨u,v,p,_,d⟩ := tables _ a.label
  change head (sample x n)=_ ∧ _ ∧ (sample x n 28=true ↔ _) ∧ sample x n 15=_
  rw [samples g,u,v,p,stored a,a.front,d,←a.front]
  have e : Source.current i (n+1)=after (Source.current i n) 4 := by
    rw [Source.current,Source.current,Nat.mul_succ,Rotor.Front.Pair.Compass.Siren.add]
  rw [e,a.pop]
  have r (w : Word) : (w.take 4).head?=w.head? := by cases w <;> rfl
  simp only [r,and_self,iff_self,eq_self]

theorem flag_iff (h : i∈Source.seeds) (n : Nat) :
    (Source.current i n).tape.take 4=flag ↔ position i n=5 := by
  have a := Source.invariant h n
  rw [a.front]
  exact (tables _ a.label).2.2.2.1

theorem delivered (g : Prepared x i) (h : i∈Source.seeds) (n : Nat) :
    Has (run x (visit*n+2066)) (-877) 4
      (if (Source.current i n).tape.take 4=flag then 6 else 0) := by
  simp only [flag_iff h]
  exact sent g n

theorem exact_time (g : Prepared x i) (h : i∈Source.seeds) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔
      ∃n,t=visit*n+2109 ∧ (Source.current i n).tape.take 4=flag := by
  rw [alarm g];simp only [flag_iff h]

end Rule30.TagRelay.Apex.Siren
