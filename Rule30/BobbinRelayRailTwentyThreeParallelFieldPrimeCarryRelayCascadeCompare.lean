import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeOrbit

/-!
One generated zero bit selects between two independent comparisons
of unbounded unary counts. Every subtraction comes first. The legal
endpoint requires the selected second count to be at least the first,
with no restriction on the unselected task.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

open Positive (Plan)

namespace Compare

structure Task (α : Type) where
  minus : Plan α
  plus : Plan α

def count (r : α → Bool) (p : Plan α) := Flag.amount (Flag.bits r p)
def value (r : α → Bool) (t : Task α) : Int := ↑(count r t.plus)-↑(count r t.minus)
def permits (r : α → Bool) (t : Task α) := count r t.minus≤count r t.plus
def equal (r : α → Bool) (t : Task α) := decide (count r t.minus=count r t.plus)

def gate (d add : Bool) : Flow.Op :=
  ⟨fun p => if p.1=d ∧ p.2=true then (if add then 2 else 0) else 1,Prod.fst⟩

def cards (d add : Bool) (p : Plan α) : Block α := p.map fun a => (gate d add,a)
def job (d : Bool) (t : Task α) := cards d false t.minus++cards d true t.plus
def select (u v : Task α) := job false u++job true v

theorem suffix (r : α → Bool) (b d add : Bool) (p : Plan α) (w : Block α) :
    offset r b (cards d add p++w)=
      (if b=d then (if add then ↑(count r p) else -↑(count r p)) else 0)+offset r b w := by
  induction p with
  | nil => simp [cards,count,Flag.amount,Flag.bits]
  | cons q p ih =>
    have g : cards d add (q::p)=(gate d add,q)::cards d add p := rfl
    have h : count r (q::p)=Flag.digit (Positive.load r q)+count r p := rfl
    rw [g,List.cons_append,balance,show next r b (gate d add,q)=b by rfl,ih,h]
    cases b <;> cases d <;> cases add <;> cases e : Positive.load r q <;>
      simp [digit,bit,gate,Flag.digit,e] <;> omega

theorem action (r : α → Bool) (b d : Bool) (t : Task α) (w : Block α) :
    offset r b (job d t++w)=(if b=d then value r t else 0)+offset r b w := by
  rw [job,List.append_assoc,suffix,suffix]
  unfold value
  split <;> simp <;> omega

theorem delta (r : α → Bool) (b : Bool) (u v : Task α) :
    offset r b (select u v)=value r (if b then v else u) := by
  have g := action r b true v []
  rw [List.append_nil,show offset r b []=0 by rfl,Int.add_zero] at g
  rw [select,action,g]
  cases b <;> simp

theorem endpoint (r : α → Bool) (b : Bool) (u v : Task α) :
    let t := if b then v else u
    (legal r b (select u v) ↔ permits r t) ∧ output r b (select u v)=equal r t := by
  obtain ⟨g,h⟩ := signs r b (select u v)
  rw [delta] at g h
  simp only [permits,equal]
  constructor
  · rw [g,value];omega
  apply Bool.eq_iff_iff.mpr
  rw [h,decide_eq_true_eq,value];omega

end Compare

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
