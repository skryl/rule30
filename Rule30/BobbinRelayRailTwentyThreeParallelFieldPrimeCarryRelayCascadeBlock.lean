import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeRecord

/-!
Signed arithmetic between two tests. Negative intermediate values
are allowed. Only the endpoint must be nonnegative for the next test.
Neither the record widths nor their nominal fees depend on the pins.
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

abbrev Item (α : Type) := Flow.Op × Pin α
abbrev Block (α : Type) := List (Item α)
abbrev Program (α : Type) := List (Block α)

def bit (r : α → Bool) (h : Item α) := Positive.load r h.2
def next (r : α → Bool) (b : Bool) (h : Item α) := h.1.next (b,bit r h)
def digit (r : α → Bool) (b : Bool) (h : Item α) := (h.1.charge (b,bit r h)).val

def charge (r : α → Bool) (b : Bool) : Block α → Nat
  | [] => 0
  | h::w => digit r b h+charge r (next r b h) w

def finalBit (r : α → Bool) (b : Bool) : Block α → Bool
  | [] => b
  | h::w => finalBit r (next r b h) w

def legal (r : α → Bool) (b : Bool) (w : Block α) := w.length≤charge r b w
def output (r : α → Bool) (b : Bool) (w : Block α) := decide (charge r b w=w.length)
def offset (r : α → Bool) (b : Bool) (w : Block α) : Int := ↑(charge r b w)-↑w.length

def block (r : α → Bool) : Block α → Tape → Tape
  | [] => id
  | h::w => fun s => record h.1 (bit r h) (block r w s)

theorem balance (r : α → Bool) (b : Bool) (h : Item α) (w : Block α) :
    offset r b (h::w)=(↑(digit r b h)-1)+offset r (next r b h) w := by
  rw [offset,charge,List.length_cons,offset];omega

theorem signs (r : α → Bool) (b : Bool) (w : Block α) :
    (legal r b w ↔ 0≤offset r b w) ∧ (output r b w=true ↔ offset r b w=0) := by
  simp only [legal,offset,output,decide_eq_true_eq];omega

theorem run (r : α → Bool) (w : Block α) (hn : 2≤n) (h : Weight.State x n i (label b))
    (f : drop x n=hold j (block r w s)) :
    Weight.State x (n+5850*w.length) (i+333*w.length+charge r b w) (label (finalBit r b w)) ∧
      drop x (n+5850*w.length)=hold j s := by
  induction w generalizing b n i with
  | nil => exact ⟨h,f⟩
  | cons o w ih =>
    rw [block,commute] at f
    obtain ⟨p,q⟩ := execute o.1 (bit r o) hn h f
    have g := ih (by omega) p q
    rw [List.length_cons,charge,finalBit,
      show n+5850*(w.length+1)=n+5850+5850*w.length by omega,
      show i+333*(w.length+1)+(digit r b o+charge r (next r b o) w)=
        i+333+digit r b o+333*w.length+charge r (next r b o) w by omega]
    exact g

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
