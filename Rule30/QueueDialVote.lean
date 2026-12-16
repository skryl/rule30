import Rule30.QueueDialBandResult
import Rule30.WatchHeadCanalPollLocal

/-!
The three-slot cyclic program 1, 01, 0 decides a majority by
exhausting just four of eight tapes. Earlier nonempty writes are
unbounded. The third vote is a genuine generated head, and both
values of the head are read in the same phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
open Tower.Sentry.Canal.Repetition (vote)
open Compass.Pulse (Word)
open Flare.Focus.Path (plus live)

structure Bits where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def Bits.result (v : Bits) := vote v.a v.b v.c

def machine : CTS.Program := ⟨3,by decide,fun i =>
  if i.val=0 then [true] else if i.val=1 then [false,true] else [false]⟩

def start (w : Word) := CTS.initial machine w
def phase (w : Word) : CTS.Config machine := ⟨⟨2,by decide⟩,w⟩

def lead : Nat → Word
  | 0 => []
  | n+1 => false::false::true::lead n

def tail (v : Bits) : Word := [v.c,false,v.a,false,false,v.b,false,true]
def output (v : Bits) : Word :=
  (if v.c then [true] else []) ++ (if v.a then [false] else []) ++
  (if v.b then [false] else []) ++ [false,true]

def tape (m : Nat) (v : Bits) := lead (3*m) ++ tail v
def K (m : Nat) := 12*m+8
def j (m : Nat) := K m+1
def state (m : Nat) (v : Bits) (i : Nat) :=
  iterateSource CTS.next (start (tape m v)) i

theorem leadPass (n : Nat) (w : Word) :
    iterateSource CTS.next (start (lead n ++ w)) (3*n) =
    start (w ++ List.replicate n false) := by
  induction n generalizing w with
  | zero => simp [lead,iterateSource]
  | succ n ih =>
    have a : iterateSource CTS.next (start (lead (n+1) ++ w)) 3 =
        start (lead n ++ (w++[false])) := by
      simp [lead,iterateSource,CTS.next,CTS.initial,machine,start]
    rw [show 3*(n+1)=3+3*n by omega,plus,a,ih,List.append_assoc,
      List.singleton_append,List.replicate_succ]

private theorem pass (v : Bits) (w : Word) :
    iterateSource CTS.next (start (tail v ++ w)) 8 = phase (w++output v) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [iterateSource,tail,start,CTS.next,CTS.initial,machine,output,phase]

private theorem clear (m : Nat) (w : Word) :
    iterateSource CTS.next (phase (List.replicate (3*m) false ++ w)) (3*m)=phase w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have y : iterateSource CTS.next (phase (List.replicate (3*m.succ) false ++ w)) 3=
        phase (List.replicate (3*m) false ++ w) := by
      rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ]
      simp [iterateSource,phase,CTS.next,machine]
    have h := plus (p:=machine) (phase (List.replicate (3*m.succ) false ++ w)) 3 (3*m)
    rw [show 3+3*m=3*m.succ by omega,y,ih] at h
    exact h

variable (m : Nat) (v : Bits)

theorem generated :
    state m v (K m)=phase (output v) := by
  rw [state,K,show 12*m+8=3*(3*m)+(8+3*m) by omega,tape,plus,leadPass,plus,pass,clear]

theorem head : (state m v (K m)).tape.head?=some v.c := by
  rw [generated]
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

private theorem persists {s : CTS.Config machine} (q : CTS.halted s) (n : Nat) :
    CTS.halted (iterateSource CTS.next s n) := by
  have e : CTS.next s=s := by
    cases s with
    | mk p w =>
      change w=[] at q
      rw [q];rfl
  induction n with
  | zero => exact q
  | succ n ih => rw [iterateSource,e];exact ih

theorem here : live machine (tape m v) (K m+1) := by
  intro i l q
  have y := persists q (K m-i)
  rw [Flare.Focus.Path.state,←plus,show i+(K m-i)=K m by omega] at y
  have f := head m v
  change (state m v (K m)).tape=[] at y
  rw [y] at f
  contradiction

private theorem casesAfter : ∀a b c:Bool,
    let p := phase (output ⟨a,b,c⟩)
    (vote a b c=true → (iterateSource CTS.next p 8).tape=[]) ∧
    (vote a b c=false → iterateSource CTS.next p 6=phase [false,true]) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> simp only [vote,Bool.false_and,Bool.and_false,Bool.true_and,Bool.false_or,Bool.or_false] <;> constructor <;> intro h <;> first | contradiction | rfl

theorem drain (q : v.result=true) : CTS.halted (state m v (K m+8)) := by
  rw [state,plus,←state,generated]
  exact (casesAfter v.a v.b v.c).1 q

theorem cycle (q : v.result=false) :
    state m v (K m+6) = phase [false,true] := by
  rw [state,plus,←state,generated]
  exact (casesAfter v.a v.b v.c).2 q

theorem regenerate (q : v.result=false) (n : Nat) :
    state m v (K m+6+3*n)=phase [false,true] := by
  induction n with
  | zero => simpa using cycle m v q
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,state,plus,←state,ih]
    rfl

theorem forever (q : v.result=false) (i : Nat) : ¬CTS.halted (state m v i) := by
  intro h
  have a := persists h (K m+6+2*i)
  rw [state,←plus,show i+(K m+6+2*i)=K m+6+3*i by omega,←state,regenerate _ _ q] at a
  exact List.cons_ne_nil _ _ a

theorem verdict : Halts CTS.next CTS.halted (start (tape m v)) ↔ v.result=true := by
  cases q : v.result with
  | false => exact iff_of_false (fun ⟨i,h⟩ => forever m v q i h) (by decide)
  | true => exact iff_of_true ⟨_,drain m v q⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
