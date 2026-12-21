import Rule30.ComplexityShieldFrame
import Rule30.BobbinLogicTailPrimeWeightTrigger

/-!
Check inverse profiles in parallel on the 243 length-five trit sequences. The kernel verifies the action on every individual column.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Shield.Fast
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Pair Pair.Prime
open Pair.Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {u v : Trace} {b d : Bool}

/- One column for each choice of five unknown trits. -/
namespace Columns

abbrev Plane := Nat × Nat
abbrev Band := List Plane

def read (i : Nat) (p : Plane) :=
  if p.1.testBit i then hot else if p.2.testBit i then warm else cold

def column (i : Nat) (w : Band) := w.map (read i)

def mask (b : Bool) := if b then 2^243-1 else 0

theorem atMask (h : i<243) (b : Bool) : (mask b).testBit i=b := by
  cases b
  · simp [mask]
  rw [mask,if_pos rfl,Nat.testBit_two_pow_sub_one,decide_eq_true h]

def com (q : Carry) : Plane := (mask q.bit,mask q.opened)
def fixed (u : Trace) : Band := u.map com

theorem constAt (h : i<243) (u : Trace) : column i (fixed u)=u := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    have p : read i (com q)=q := by
      rw [read,com];simp only [atMask h];cases q <;> rfl
    change read i (com q)::column i (fixed u)=q::u
    rw [p,ih]

def act (p : Plane) (b : Nat) : Plane := (b ^^^ (p.1 ||| p.2),(b ^^^ (p.1 ||| p.2)) ||| p.1)

theorem atAct (i : Nat) (p : Plane) (b : Nat) :
    read i (act p b)=(read i p).next (b.testBit i) ∧
      (act p b).1.testBit i=((read i p).next (b.testBit i)).bit := by
  simp only [act,read,Nat.testBit_xor,Nat.testBit_or]
  have aux (a c d : Bool) :
      (if a ^^ (c || d) then hot else if (a ^^ (c || d)) || c then warm else cold)=
          (if c then hot else if d then warm else cold).next a ∧
        (a ^^ (c || d))=((if c then hot else if d then warm else cold).next a).bit := by
    cases a <;> cases c <;> cases d <;> decide
  exact aux _ _ _

def next : Band → Nat → Band
  | [],_ => []
  | p::w,b => act p b::next w (act p b).1

theorem nextAt (i : Nat) (w : Band) (b : Nat) :
    column i (next w b)=Profile.cross (column i w) (b.testBit i) := by
  induction w generalizing b with
  | nil => rfl
  | cons p w ih =>
    change read i (act p b)::column i (next w (act p b).1)=
      (read i p).next (b.testBit i)::Profile.cross (column i w) _
    rw [(atAct i p b).1,ih,(atAct i p b).2]

def run (w : Band) : Nat → Band
  | 0 => w
  | n+1 => next (run w n) (mask ((raw true).testBit n))

theorem runAt (h : i<243) (w : Band) (n : Nat) :
    column i (run w n)=walk (column i w) (raw true).testBit n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,nextAt,ih,atMask h,walk]

def mix (m p q : Nat) := (m &&& p) ||| (((2^243-1) ^^^ m) &&& q)

theorem mixAt (h : i<243) (m p q : Nat) :
    (mix m p q).testBit i=if m.testBit i then p.testBit i else q.testBit i := by
  simp only [mix,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true h]
  cases m.testBit i <;> simp

def branch (m : Nat) : Band → Band → Band
  | p::w,q::z => (mix m p.1 q.1,mix m p.2 q.2)::branch m w z
  | _,_ => []

theorem branchAt (h : i<243) {w z : Band} (e : w.length=z.length) (m : Nat) :
    column i (branch m w z)=if m.testBit i then column i w else column i z := by
  induction w generalizing z with
  | nil =>
    cases z
    · simp [branch,column]
    simp at e
  | cons p w ih =>
    cases z with
    | nil => simp at e
    | cons q z =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at e
      change read i _::column i (branch m w z)=
        if m.testBit i then read i p::column i w else read i q::column i z
      rw [ih e]
      simp only [read,mixAt h]
      cases m.testBit i <;> rfl

end Columns

end Field.Shield.Fast
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
