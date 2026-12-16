import Rule30.CompassSirenGrow

/-! A Siren program whose first plainKey output provides its own future trigger. Diagnostics change a single appendant, preserving its length or dropping it altogether. -/
namespace Rule30.CyclicScan.HornRepair
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

def original : Plan.Target where
  prog := ⟨2,by decide,fun i => if i.val=0 then [true,false] else []⟩
  mark := 1
  width := 2
  expands := by decide
  fits := by decide

def compiled := target original
def input (p : Nat) (b : Bool) : Word := true::List.replicate (2*p+if b then 0 else 1) false

def long : Word := encode [true,false]
def chip : Word := [false,false,true,false]
def zero : Word := [false,false,false,false]
def date (p : Nat) := 2*p+1
def firstPop (p : Nat) := 4*date p

inductive Edit where
  | nick
  | skipTwin (r : Nat)
  deriving DecidableEq, Repr

inductive Test where
  | clean (b : Bool)
  | patch (e : Edit)
  deriving DecidableEq, Repr

inductive Key where | boot | blank | fire | plainKey
  deriving DecidableEq, Repr

inductive Mode where | yes | no | hurt
  deriving DecidableEq, Repr

open Key Mode Edit Test

def atPop (p : Nat) : Edit → Nat
  | nick => firstPop p
  | skipTwin r => firstPop p+10+4*r

def change : Edit → Word
  | nick => chip
  | skipTwin _ => []

def sourceBit : Test → Bool
  | clean b => b
  | patch _ => true

def key (p k : Nat) : Key :=
  if k=0 then boot
  else if k=firstPop p ∨ firstPop p+8≤k ∧ (k%4=1 ∨ k%4=2) then fire
  else if firstPop p<k ∧ k%8=0 then plainKey
  else blank

def standard (b : Bool) : Mode := if b then yes else no

def mode (p : Nat) (s : Test) (k : Nat) : Mode :=
  match s with
  | clean b => standard b
  | patch nick => if firstPop p<k ∧ k≤firstPop p+9 then hurt else yes
  | patch (skipTwin _) => yes

def send : Key → Mode → Word
  | boot,_ | plainKey,no => long
  | fire,yes => flag
  | _,_ => []

def on (q : Key) (b : Mode) := !(send q b).isEmpty

def revise (p : Nat) (s : Test) (k : Nat) (w : Word) :=
  match s with
  | clean _ => w
  | patch e => if k=atPop p e then change e else w

def head (p : Nat) (s : Test) (k : Nat) := on (key p k) (mode p s k)
def push (p : Nat) (s : Test) (k : Nat) :=
  revise p s k (send (key p k) (mode p s k))

def queue (p : Nat) (s : Test) : Nat → Word
  | 0 => encode (input p (sourceBit s))
  | k+1 => (queue p s k).tail ++ push p s k

theorem plainKeyRule (k : Nat) (h : k%8=0) : Bell.emit compiled k true=long := by
  have e : Bell.phase compiled k=⟨0,by decide⟩ := Fin.ext h
  rw [Bell.emit,e]
  rfl

theorem flagRule (k : Nat) (h : k%8=4 ∨ k%4=1 ∨ k%4=2) :
    Bell.emit compiled k true=flag := by
  have f : ∀i : Fin compiled.prog.size, i.val=4 ∨ i.val%4=1 ∨ i.val%4=2 →
      compiled.prog.rules i=flag := by decide
  exact f (Bell.phase compiled k) (by change k%8=4 ∨ k%8%4=1 ∨ k%8%4=2;omega)

theorem emits (p k : Nat) (m : Mode) :
    Bell.emit compiled k (on (key p k) m)=send (key p k) m := by
  unfold key
  split
  · exact plainKeyRule k (by omega)
  split
  · rename_i h
    unfold firstPop date at h
    cases m
    · exact flagRule k (by omega)
    · rfl
    rfl
  split
  · cases m
    · rfl
    · exact plainKeyRule k (by omega)
    rfl
  cases m <;> rfl

theorem push_eq (p : Nat) (s : Test) (k : Nat) :
    push p s k=revise p s k (Bell.emit compiled k (head p s k)) := by
  rw [push,head,emits]

theorem cuts (p : Nat) (e : Edit) :
    key p (atPop p e)=fire ∧ key p (atPop p e+1)=blank ∧
    mode p (patch e) (atPop p e)=yes := by
  cases e <;> simp (disch := omega) only [key,mode,atPop,firstPop,date,if_pos,if_neg,true_or,and_true,true_and,ite_true]

theorem recovers (p : Nat) :
    key p (firstPop p+9)=fire ∧ key p (firstPop p+10)=fire := by
  simp (disch := omega) only [key,firstPop,date,if_pos,if_neg,true_or,and_true,true_and,ite_true]

end Rule30.CyclicScan.HornRepair
