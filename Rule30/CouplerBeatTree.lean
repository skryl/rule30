import Rule30.BeatWake
import Rule30.CenterMasks

/-! Adaptive certificates for the displacement of a first mismatch.
A leaf gives the class and the potential. A branch asks one more bit
strictly east of the first mismatch, beginning with its next neighbor.
The checked implication keeps the low class invariant. -/
namespace Rule30.Coupler.Beat.Wake
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {p r v n t f : Nat}

inductive Tree where
  | leaf (code : Nat)
  | fork (zero one : Tree)

abbrev Map := Nat → Tree

def value : Tree → Row → Int → Nat
  | .leaf v,_,_ => v
  | .fork z o,x,i => if x i then value o x (i+1) else value z x (i+1)

def top : Tree → Nat
  | .leaf v => v
  | .fork z o => max (top z) (top o)

/-- Maximum value among all continuations after n known bits of w. -/
def limit : Tree → Nat → Nat → Nat
  | .leaf v,_,_ => v
  | .fork z o,0,_ => max (top z) (top o)
  | .fork z o,n+1,w =>
    if w.testBit 0 then limit o n (w/2) else limit z n (w/2)

def phase (a i : Int) := ((a+i)%80).toNat
def grade (c : Map) (x : Row) (a i : Int) := value (c (phase a i)) x (i+1)

/-- The first new mismatch is r positions from the leftmost possible
site. Its signed displacement from the old one is r−1. -/
def accept (v u r : Nat) : Bool :=
  if v<1024 then decide (u<1024 ∧ u+5*r≤v+8)
  else decide (u+11≤v+5*r)

def Valid (v u : Nat) (d : Int) : Prop :=
  if v<1024 then u<1024 ∧ (u:Int)+5*d≤v+3
  else (u:Int)+6≤v+5*d

/-- Scan successive outputs from old site i−1. Any unknown eastern
bits used to determine the next potential are universally quantified. -/
def scan (c : Map) (v p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,r,y =>
    let q := (p+9+r)%80
    if y.testBit 0=pattern.testBit q then scan c v p n (r+1) (y/2)
    else accept v (limit (c q) n (y/2)) r

def project (p w t : Nat) :=
  driven ((bit ((p:Int)-1)).toNat+2*((!(bit p)).toNat+2*w))
    (bit ((p:Int)-2)) % 2^(t+1)

/-- Widen the input cylinder if its known projection does not already
certify the transition. Exhausting the fuel rejects the certificate. -/
def inspect (c : Map) (v p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | f+1,t,w =>
    if scan c v p (t+1) 0 (project p w t) then true
    else inspect c v p f (t+1) w && inspect c v p f (t+1) (w+2^t)

def certify (c : Map) (p : Nat) : Tree → Nat → Nat → Bool
  | .leaf v,t,w => inspect c v p 20 t w
  | .fork z o,t,w => certify c p z (t+1) w && certify c p o (t+1) (w+2^t)

def passed (c : Map) (p : Nat) : Bool :=
  decide (top (c p)≤1065) && certify c p (c p) 0 0

theorem upperCode (z : Tree) (x : Row) (i : Int) : value z x i≤top z := by
  induction z generalizing i with
  | leaf _ => exact Nat.le_refl _
  | fork z o l r =>
    rw [value,top]
    split
    · exact Nat.le_trans (r _) (Nat.le_max_right ..)
    exact Nat.le_trans (l _) (Nat.le_max_left ..)

theorem cap (z : Tree) (x : Row) (i : Int) (n : Nat) :
    value z x i≤limit z n (word x i n) := by
  induction z generalizing i n with
  | leaf _ => exact Nat.le_refl _
  | fork z o l r =>
    cases n with
    | zero => exact upperCode _ _ _
    | succ n =>
      rw [value,limit,tail,word_bit _ _ (by omega),Int.natCast_zero,Int.add_zero]
      split
      · exact r _ _
      exact l _ _

theorem phaseCast (a i : Int) : (phase a i:Int)=(a+i)%80 := by
  unfold phase
  omega

theorem phaseBound (a i : Int) : phase a i<80 := by unfold phase;omega

theorem phaseNext (a i : Int) (r : Nat) :
    phase (a+10) (i-1+(r:Int))=(phase a i+9+r)%80 := by
  have p := phaseCast a i
  have e := phaseCast (a+10) (i-1+(r:Int))
  omega

theorem spotBound (h : Spot x a i) (g : Spot (step x) (a+10) j) : i-1≤j := by
  apply Int.le_of_not_gt
  intro d
  apply g.2
  rw [step,h.1 _ (by omega),h.1 _ (by omega),h.1 _ (by omega),
    show a+(j-1)=a+j-1 by omega,show a+(j+1)=a+j+1 by omega,tick]
  congr 1;omega

theorem projection (h : Spot x a i) (t : Nat) :
    project (phase a i) (word x (i+1) t) t=word (step x) (i-1) (t+1) := by
  have b : x i=!(bit (phase a i)) := by
    rw [same (i:=phase a i) (p:=a+i) (by have := phaseCast a i;omega)]
    have z := h.2
    cases w : x i <;> cases y : bit (a+i) <;> simp [w,y] at *
  have p := phaseCast a i
  have l : x (i-1)=bit ((phase a i:Int)-1) :=
    (h.1 _ (by omega)).trans (same (by omega))
  have d : x (i-2)=bit ((phase a i:Int)-2) :=
    (h.1 _ (by omega)).trans (same (by omega))
  rw [project,show i-1=i-2+1 by omega,Center.Masks.word_next,d,
    show i-2+1=i-1 by omega,word,l,show i-1+1=i by omega,word,b]

theorem extend (x : Row) (i : Int) (n : Nat) :
    word x i (n+1)=if x (i+n) then word x i n+2^n else word x i n := by
  induction n generalizing i with
  | zero => cases l : x i <;> simp [word,l]
  | succ n ih =>
    rw [word,ih,word,show i+1+↑n=i+↑(n+1:Nat) by omega,Nat.pow_succ]
    split <;> omega

end Rule30.Coupler.Beat.Wake
