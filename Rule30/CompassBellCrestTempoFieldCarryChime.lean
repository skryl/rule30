import Rule30.CompassBellCrestTempoFieldCarryRecurTagClock

/-! A two-contact tag run with infinitely recurring generated operands.
After the data, two zero operands restore the selector between tests.
The selector determines which of two different phase commands
appends the next two cycles to the growing tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)
open CTS (Program Config)


def major (a : Bool) := [a,true]++z 32
def secondPair (a : Bool) := [a,false]++z 16
def thirdPair (a : Bool) := [a,false]++z 10
def loop (a : Bool) := major a++(secondPair a++thirdPair (!a))

def rule (i : Nat) : Word :=
  if i=0 then block false true else if i=1 then block false false else
  if i=2 then loop false else if i=3 then piece false else
  if i=4 then piece true else if i=5 then guide else if i=6 then z 16 else
  if i=16 then block true true else if i=17 then block true false else
  if i=18 then loop true else if i=26 then loop true++loop true else
  if i=28 then loop false++loop false else []

def program : CTS.Program where
  size := 32
  positive := by decide
  rules i := rule i.val

def target : Plan.Target where
  prog := program
  mark := ⟨25,by decide⟩
  width := 128
  expands := by decide
  fits := by decide +kernel

abbrev Entry := CTS.Config program
def cfg (p : Nat) (w : Word) : Entry := ⟨⟨p%32,Nat.mod_lt _ (by decide)⟩,w⟩
def go (s : Entry) (i : Nat) := iterateSource CTS.next s i
def Path (s : Entry) (i : Nat) (t : Entry) :=
  go s i=t ∧ ∀j<i,¬target.marked (go s j)

def batch (p : Nat) : Word → Word
  | [] => []
  | b::w => (if b then rule (p%32) else [])++batch (p+1) w
def safe (p : Nat) : Word → Bool
  | [] => true
  | b::w => (!(decide (p%32=25) && b)) && safe (p+1) w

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
      have a : p%32=25 := congrArg Fin.val f.1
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

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
