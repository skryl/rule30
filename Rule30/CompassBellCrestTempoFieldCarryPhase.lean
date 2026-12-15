import Rule30.CompassBellCrestTempoFieldCarryScan

/-! A productive cyclic tag source. One pass writes variable
length blocks. In the next pass the actual phase at an occupied
block determines whether its appendant contains one or two
copies. The last generated probe tests its phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)
open CTS (Program Config initial)

def H : Word := [true,false,false,false,false,false,false,false]
def S : Word := [false,false,false,true,false,false,false,false]
def tail : Word := [false,false,false,true,true,false,false,false]

def data (b : Bool) : Word := [false,!b,b,false,false,false,false,false]
def piece (b : Bool) : Word :=
  if b then [true,false,false,false] else [false,false,false,false,false,false,false,false]

def rule (i : Nat) : Word :=
  if i=0 then H++H else if i=1 then piece false else if i=2 then piece true else
  if i=3 then S else if i=4 then H else []

def program : Program where
  size := 8
  positive := by decide
  rules i := rule i.val

def target : Plan.Target where
  prog := program
  mark := ⟨7,by decide⟩
  width := 16
  expands := by decide
  fits := by decide +kernel

abbrev Entry := Config program
def cfg (p : Nat) (w : Word) : Entry := ⟨⟨p%8,Nat.mod_lt _ (by decide)⟩,w⟩
def go (s : Entry) (i : Nat) := iterateSource CTS.next s i
def Path (s : Entry) (i : Nat) (t : Entry) :=
  go s i=t ∧ ∀j<i,¬target.marked (go s j)

def batch (p : Nat) : Word → Word
  | [] => []
  | b::w => (if b then rule (p%8) else [])++batch (p+1) w
def safe (p : Nat) : Word → Bool
  | [] => true
  | b::w => (!(decide (p%8=7) && b)) && safe (p+1) w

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

theorem same {p q : Nat} (h : p%8=q%8) (w : Word) : cfg p w=cfg q w := by
  unfold cfg
  congr 1
  exact Fin.ext h

theorem pop (p : Nat) (b : Bool) (w : Word) :
    CTS.next (cfg p (b::w))=cfg (p+1) (w++if b then rule (p%8) else []) := by
  cases b <;> simp [cfg,CTS.next,program] <;> omega

theorem pass (p : Nat) (u v : Word) (h : safe p u=true) :
    Path (cfg p (u++v)) u.length (cfg (p+u.length) (v++batch p u)) := by
  induction u generalizing p v with
  | nil => simp [Path,batch,go,iterateSource]
  | cons b u ih =>
    rw [safe,Bool.and_eq_true] at h
    let w := if b then rule (p%8) else []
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
      have a : p%8=7 := congrArg Fin.val f.1
      have c : b=true := Option.some.inj f.2
      have e := h.1
      simp [a,c] at e
    | succ k =>
      rw [go,iterateSource,pop,List.append_assoc]
      exact q.2 k (by omega)

def input : Word → Word
  | [] => tail
  | b::w => data b++input w
def chunks : Word → Word
  | [] => []
  | b::w => piece b++chunks w
def generated (w : Word) := chunks w++(S++H)
def start (w : Word) := cfg 0 (input w)
def firstPass (w : Word) := 8*(w.length+1)

theorem inLength (w : Word) : (input w).length=firstPass w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [input,List.length_append,ih,firstPass,firstPass,List.length_cons]
    rw [show (data b).length=8 by rfl]
    omega

theorem letter (b : Bool) (v : Word) :
    Path (cfg 0 (data b++v)) 8 (cfg 0 (v++piece b)) := by
  have q := pass 0 (data b) v (by cases b <;> decide)
  rw [show batch 0 (data b)=piece b by cases b <;> decide,show (data b).length=8 by rfl] at q
  exact q

theorem endLetter (v : Word) :
    Path (cfg 0 (tail++v)) 8 (cfg 0 (v++(S++H))) := pass 0 tail v (by decide)

theorem write (w v : Word) :
    Path (cfg 0 (input w++v)) (firstPass w) (cfg 0 (v++generated w)) := by
  induction w generalizing v with
  | nil => exact endLetter v
  | cons b w ih =>
    rw [input,List.append_assoc,show firstPass (b::w)=8+firstPass w by
      unfold firstPass;rw [List.length_cons];omega]
    have k := ih (v++piece b)
    rw [← List.append_assoc] at k
    have r := (letter b (input w++v)).then k
    simpa only [generated,chunks,List.append_assoc] using r

theorem written (w : Word) : Path (start w) (firstPass w) (cfg 0 (generated w)) := by
  simpa only [List.append_nil,List.nil_append] using write w []

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
