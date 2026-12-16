import Rule30.CompassBellApertureSevenSoundPortRivetTallySignal

/-! A fixed cyclic tag program. Two independent first bits and
arbitrarily many later choices. Every seven-command block writes a
zero, at one of two different commands. The last three conditional
writes align the two equal cases and the two unequal cases. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus)
open Tally (Data unequal slot)

def program : CTS.Program := ⟨7,by decide,fun i => match i.val with
  | 0 => [false]
  | 1 => [false]
  | 2 => [true]
  | 3 => [false,false,true]
  | 4 => [false,false]
  | 5 => [true]
  | _ => [false,false,true]⟩

def cfg (k : Nat) (v : Word) : CTS.Config program :=
  ⟨⟨k%7,Nat.mod_lt _ (by decide)⟩,v⟩
def zeros (m : Nat) := List.replicate m false
def block (u : Bool) : Word := [false,false,false,false,u,!u,false]
def pack (w : Word) := w.flatMap block
def input (p : Data) (w : Word) : Word := [p.1,p.2,true] ++ pack w
def current (p : Data) (w : Word) := state program (input p w)
def halt (p : Data) (w : Word) := Halts CTS.next CTS.halted (CTS.initial program (input p w))
def Good (m : Nat) := 2≤m ∧ m%7=0
def start (m : Nat) := 3+7*m
def release (m : Nat) := start m+3
def finish (m : Nat) := release m+m+1
def Covers (m k : Nat) (p : Data) := k≤finish m ∨ unequal p=false

def fan (p : Data) := slot p.1 false ++ slot p.2 false ++ [true]
def phase (p : Data) (w : Word) : Nat → Word
  | 0 => input p w
  | 1 => [p.2,true] ++ pack w ++ slot p.1 false
  | 2 => [true] ++ pack w ++ slot p.1 false ++ slot p.2 false
  | _ => pack w ++ fan p

def issued (u : Bool) (r : Nat) :=
  (if 5≤r then slot u false else []) ++ (if 6≤r then slot (!u) false else [])

def lane (u : Bool) (v : Word) (r : Nat) :=
  (block u).drop r ++ v ++ issued u r

variable {w xs ys : Word} {p : Data} {m n i j k r : Nat}

theorem add (p : Data) (w : Word) (i j : Nat) :
    current p w (i+j)=iterateSource CTS.next (current p w i) j := plus _ _ _

theorem initial (p : Data) (w : Word) (l : k≤3) :
    current p w k=cfg k (phase p w k) := by
  rcases p with ⟨a,b⟩
  rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega with e|e|e|e <;>
    rw [e] <;> cases a <;> cases b <;> first | rfl |
      simp [current,state,iterateSource,CTS.initial,CTS.next,program,phase,
        cfg,input,fan,slot,List.append_assoc] <;> rfl

theorem step (u : Bool) (v : Word) (l : r<7) :
    iterateSource CTS.next (cfg 3 (block u ++ v)) r=
      cfg (3+r) (lane u v r) := by
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega with
    e|e|e|e|e|e|e <;> rw [e] <;> cases u <;> first | rfl |
      simp [iterateSource,CTS.next,program,cfg,block,lane,issued,slot,List.append_assoc] <;> rfl

theorem done (u : Bool) (v : Word) :
    iterateSource CTS.next (cfg 3 (block u ++ v)) 7=cfg 3 (v++[false]) := by
  cases u <;> simp [iterateSource,CTS.next,program,cfg,block,List.append_assoc] <;> rfl

theorem bank (xs ys v : Word) :
    iterateSource CTS.next (cfg 3 (pack (xs++ys) ++ v)) (7*xs.length)=
      cfg 3 (pack ys ++ v ++ zeros xs.length) := by
  induction xs generalizing v with
  | nil => simp [zeros,iterateSource]
  | cons u xs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,plus]
    rw [show pack (u::xs ++ ys) ++ v=block u ++ (pack (xs++ys) ++ v)
        by simp [pack,List.append_assoc],done,List.append_assoc,ih]
    simp [zeros,List.replicate_succ,List.append_assoc]

theorem boundary (p : Data) (xs ys : Word) :
    current p (xs++ys) (start xs.length)=
      cfg 3 (pack ys ++ fan p ++ zeros xs.length) := by
  rw [start,add,initial _ _ (by decide)]
  exact bank xs ys (fan p)

theorem interior (p : Data) (xs ys : Word) (u : Bool) (l : r<7) :
    current p (xs++u::ys) (start xs.length+r)=
      cfg (3+r) (lane u (pack ys ++ fan p ++ zeros xs.length) r) := by
  rw [add,boundary,show pack (u::ys) ++ fan p ++ zeros xs.length=
    block u ++ (pack ys ++ fan p ++ zeros xs.length) by simp [pack,List.append_assoc]]
  exact step u _ l

theorem rear (p : Data) (w : Word) :
    current p w (start w.length)=cfg 3 (fan p ++ zeros w.length) := by
  simpa [pack] using boundary p w []

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
