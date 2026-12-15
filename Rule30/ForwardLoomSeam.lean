import Rule30.Simulation

/-! A stationary test of generated pairs. The first-pass source
groups are b010 and the terminator 1000. The corresponding data at
the next sweep are an optional 01 and a compulsory 00 per group,
followed by a final 01. The mark is a genuine issue of 11. -/
namespace Rule30.ForwardLoom.Seam
open CTS

abbrev Word := List Bool
def pair := [false,true]
def pad := [false,false]
def loop := [false,false,false,true]
def program : Program := ⟨4,by decide,fun i =>
  match i.val with
  | 0 => pair
  | 1 => [true,true]
  | 2 => pad
  | _ => loop⟩

abbrev State := Config program

def phase (q : Bool) : Fin program.size :=
  if q then ⟨2,by decide⟩ else ⟨0,by decide⟩

def node (q : Bool) (w : Word) : State := ⟨phase q,w⟩
def issued (s : State) : Word :=
  if s.tape.head?=some true then program.rules s.phase else []
def marked (s : State) := issued s=[true,true]
def after (s : State) (n : Nat) := iterateSource CTS.next s n

def raw : Word → Word
  | [] => [true,false,false,false]
  | b::w => b::false::true::false::raw w

def start (w : Word) := initial program (raw w)
def opt (b : Bool) := if b then pair else []
def train : Word → Word
  | [] => pair
  | b::w => opt b ++ pad ++ train w

def pile : Nat → Word
  | 0 => []
  | n+1 => pile n ++ loop

def entry (q : Bool) (w : Word) (n : Nat) := node q (train w ++ pile n)
def repeatAt (n : Nat) := node false (pile (n+1))

def cost (b : Bool) := if b then 4 else 2
def count : Word → Nat → Nat
  | _,0 => 0
  | [],_+1 => 0
  | b::w,i+1 => cost b + count w i

def turn (q b : Bool) := if b then q else !q
def hit (q b : Bool) := b && !q

def first : Bool → Word → Option Nat
  | q,[] => if q then none else some 0
  | q,b::w => if hit q b then some 0 else (first (turn q b) w).map Nat.succ

def steps (w : Word) := 4*w.length+4
def whereAt (w : Word) (i : Nat) := steps w+(count w i+1)
def shift (i : Nat) := 20*i+16
def date (i : Nat) := 4+shift i

theorem combine (s : State) (m n : Nat) :
    after s (m+n)=after (after s m) n := by
  induction m generalizing s with
  | zero => simp [after,iterateSource]
  | succ m ih =>
    unfold after
    rw [Nat.succ_add,iterateSource]
    exact ih _

structure Path (s : State) (n : Nat) (u : State) : Prop where
  same : after s n=u
  clear : ∀t<n,¬marked (after s t)

def First (s : State) (n : Nat) :=
  marked (after s n) ∧ ∀t<n,¬marked (after s t)

def Safe (s : State) := ∀t,¬marked (after s t)

end Rule30.ForwardLoom.Seam
