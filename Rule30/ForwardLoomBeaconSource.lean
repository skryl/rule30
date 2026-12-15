import Rule30.ForwardLoomBeaconFrame

/-! One sweep through all triples. Nonempty triples append one
symbol. The local writer supplies its value even in the case
where the zero actually comes from slot two of the source. -/
namespace Rule30.ForwardLoom.Beacon.Source
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (plus)

abbrev State := CTS.Config program
def cfg (p : Nat) (w : Word) : State := ⟨⟨p%3,by change p%3<3;omega⟩,w⟩
def atStep (s : State) := iterateSource CTS.next s
def tape (xs : List Job) := xs.flatMap triple
def writes (xs : List Job) := xs.filterMap id

def read (x : Row) (n : Nat) :=
  let w := display x n
  if w=[false,false,false] then none else w.head?

theorem fromEntry {x : Row} {n : Nat} {s : Job} (a : Entry x n s) : read x n=s := by
  simp only [read,a.triple]
  cases s with
  | none => rfl
  | some v => cases v <;> rfl

theorem add (s : State) (u v : Nat) :
    atStep s (u+v)=atStep (atStep s u) v := plus ..

theorem size (xs : List Job) : (tape xs).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [tape,List.flatMap_cons,List.length_append,show xs.flatMap triple=tape xs from rfl,
      ih,List.length_cons,show (triple s).length=3 from rfl]
    omega

theorem turn (s : Job) (w : Word) :
    atStep (cfg 0 (triple s++w)) 3=cfg 0 (w++s.toList) := by
  cases s with
  | none => simp [atStep,iterateSource,CTS.next,cfg,program,triple,bit]
  | some v => cases v <;> simp [atStep,iterateSource,CTS.next,cfg,program,triple,bit]

theorem pass (xs : List Job) (w : Word) :
    atStep (cfg 0 (tape xs++w)) (3*xs.length)=cfg 0 (w++writes xs) := by
  induction xs generalizing w with
  | nil => simp [tape,writes];rfl
  | cons s xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)=3+3*xs.length by omega,
      show tape (s::xs)=triple s++tape xs by simp [tape],List.append_assoc,
      add,turn,List.append_assoc,ih]
    cases s <;> simp [writes]

theorem generated (xs : List Job) :
    atStep (CTS.initial program (tape xs)) (3*xs.length)=cfg 0 (writes xs) := by
  have h := pass xs []
  rw [List.append_nil,List.nil_append] at h
  exact h

def tails : Nat → Word
  | 0 => []
  | n+1 => true::false::false::tails n

def output (v : Bool) (k : Nat) := v::(!v)::tails (3*k)
def Valid (xs : List Job) := ∃ v k,writes xs=output v k
def frontTape (v : Bool) : Word := if v then [true] else [false,true]

def zeros (n : Nat) := List.replicate n false

theorem length (n : Nat) : (tails n).length=3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tails,ih];omega

theorem drain (n : Nat) (w : Word) :
    atStep (cfg 2 (tails n++w)) (3*n)=cfg 2 (w++zeros n) := by
  induction n generalizing w with
  | zero => simp [tails,zeros];rfl
  | succ n ih =>
    have h (v : Word) : atStep (cfg 2 (true::false::false::v)) 3=cfg 2 (v++[false]) := by
      simp [atStep,iterateSource,CTS.next,cfg,program]
    rw [tails,List.cons_append,List.cons_append,List.cons_append,
      show 3*(n+1)=3+3*n by omega,add,h,List.append_assoc,ih,List.append_assoc]
    simp [zeros,List.replicate_succ]

theorem second (v : Bool) (k : Nat) :
    atStep (cfg 0 (output v k)) (2+9*k)=cfg 2 (frontTape v++zeros (3*k)) := by
  have h : atStep (cfg 0 (output v k)) 2=cfg 2 (tails (3*k)++frontTape v) := by
    cases v <;> simp [atStep,iterateSource,CTS.next,cfg,program,output,frontTape]
  rw [add,h,show 9*k=3*(3*k) by omega,drain]

end Rule30.ForwardLoom.Beacon.Source
