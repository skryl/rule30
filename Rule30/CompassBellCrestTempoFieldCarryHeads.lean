import Rule30.CompassBellCrestTempoFieldCarryPhaseFamily

/-! A second generation writes a running selector as an actual
tape symbol before each operand. The resulting consecutive heads
are the exact two heads parsed by the moving Queue reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open CTS (Program Config)
open Phase (parity parityAppend)

def z (n : Nat) : Word := List.replicate n false
def data (b : Bool) : Word := z 3++[!b,b]++z 27
def pad (b : Bool) : Word := z 6++[b]++z 25
def tail : Word := z 5++[true]++z 26
def piece (b : Bool) := [b,!b]++z (if b then 14 else 30)
def fill (b : Bool) := if b then z 16 else []
def guide := z 2++[true]++z 37
def block (a b : Bool) := [a,b]++z (if b then 14 else 30)
def H : Word := true::z 31
def S (a : Bool) := z 3++[a,true]++z 27
def trailer (a : Bool) := S a++H

def rule (i : Nat) : Word :=
  if i=0 then block false true else if i=1 then block false false else
  if i=2 then trailer false else if i=3 then piece false else
  if i=4 then piece true else if i=5 then guide else if i=6 then z 16 else
  if i=8 then H++H else if i=9 then H++H else if i=12 then S false else
  if i=16 then block true true else if i=17 then block true false else
  if i=18 then trailer true else if i=24 then H else if i=25 then H else []

def program : Program where
  size := 32
  positive := by decide
  rules i := rule i.val

def target : Plan.Target where
  prog := program
  mark := ⟨28,by decide⟩
  width := 64
  expands := by decide
  fits := by decide +kernel

abbrev Entry := Config program
def cfg (p : Nat) (w : Word) : Entry := ⟨⟨p%32,Nat.mod_lt _ (by decide)⟩,w⟩
def go (s : Entry) (i : Nat) := iterateSource CTS.next s i
def Path (s : Entry) (i : Nat) (t : Entry) :=
  go s i=t ∧ ∀j<i,¬target.marked (go s j)

def batch (p : Nat) : Word → Word
  | [] => []
  | b::w => (if b then rule (p%32) else [])++batch (p+1) w
def safe (p : Nat) : Word → Bool
  | [] => true
  | b::w => (!(decide (p%32=28) && b)) && safe (p+1) w

variable {s t r : Entry} {i j : Nat} {u v w : Word} {a b : Bool}

theorem plus (s : Entry) (i j : Nat) : go s (i+j)=go (go s i) j :=
  Focus.Path.plus s i j

theorem Path.then (g : Path s i t) (h : Path t j r) : Path s (i+j) r := by
  refine ⟨by rw [plus,g.1,h.1],?_⟩
  intro k l
  by_cases m : k<i
  · exact g.2 k m
  rw [show k=i+(k-i) by omega,plus,g.1]
  exact h.2 _ (by omega)

theorem same {p q : Nat} (h : p%32=q%32) (w : Word) : cfg p w=cfg q w := by
  unfold cfg
  congr 1
  exact Fin.ext h

theorem pop (p : Nat) (b : Bool) (w : Word) :
    CTS.next (cfg p (b::w))=cfg (p+1) (w++if b then rule (p%32) else []) := by
  cases b <;> simp [cfg,CTS.next,program] <;> omega

theorem pass (p : Nat) (u v : Word) (h : safe p u=true) :
    Path (cfg p (u++v)) u.length (cfg (p+u.length) (v++batch p u)) := by
  induction u generalizing p v with
  | nil => simp [Path,batch,go,iterateSource]
  | cons b u ih =>
    rw [safe,Bool.and_eq_true] at h
    let w := if b then rule (p%32) else []
    have q := ih (p+1) (v++w) h.2
    rw [List.append_assoc,show p+1+u.length=p+(u.length+1) by omega] at q
    rw [List.cons_append,List.length_cons,batch]
    constructor
    · rw [go,iterateSource,pop,List.append_assoc]
      exact q.1
    intro k l
    cases k with
    | zero =>
      intro f
      have a : p%32=28 := congrArg Fin.val f.1
      have c : b=true := Option.some.inj f.2
      have e := h.1
      simp [a,c] at e
    | succ k =>
      rw [go,iterateSource,pop,List.append_assoc]
      exact q.2 k (by omega)


theorem blanks (p n : Nat) (v : Word) :
    Path (cfg p (z n++v)) n (cfg (p+n) v) := by
  have h (p : Nat) : safe p (z n)=true ∧ batch p (z n)=[] := by
    induction n generalizing p with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      have q := ih (p+1)
      rw [show z (n+1)=false::z n by rfl,safe,batch,q.1,q.2]
      simp
  have t := pass p (z n) v (h p).1
  rwa [(h p).2,List.append_nil,show (z n).length=n by simp [z]] at t

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
