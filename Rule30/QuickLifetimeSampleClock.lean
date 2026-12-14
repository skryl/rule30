import Rule30.QuickLifetimeMemory
import Rule30.FiniteDriver

/-!
A 54-tick sampler. The inverse scan is a finite state machine on
the left half-line. Its fixed point supplies a single ultimately
periodic left rail without consulting the mutable right word.
-/
namespace Rule30.Quick.Seven.Sampler
open FiniteDriver (Machine bit joint)
open Decade (Rail Pair packed rewind)

def schedule (d : Nat) : Pair :=
  ((0x2ffadff5bff09d:Nat).testBit d,(0x10002000e02:Nat).testBit d)

def pass (q : Pair) : Machine where
  state := joint (bit q.1) (bit q.2)
  out s _ := s.1
  next s b := Decade.push b s

def driver (t : Nat) : Nat → Machine
  | 0 => Machine.identity
  | n+1 => (pass (schedule t)).comp (driver (t+1) n)

theorem backward (r : Rail) (q : Pair) : (pass q).run r=Decade.pull r q := by
  have s (i : Nat) : (pass q).history r i=Decade.pairs r q i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Machine.history,ih];rfl
  funext i
  rw [Machine.run,s];rfl

theorem scan (r : Rail) (t n : Nat) :
    (driver t n).run r=rewind r schedule t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [driver,Machine.combine,backward,ih,rewind]

def rail := (driver 0 54).source

theorem fixed : rewind rail schedule 0 54=rail := by
  rw [←scan]
  exact (driver 0 54).fixed (fun _ _ => rfl)

theorem periodic : ∃ k d : Nat, 0<d ∧ k+d≤(driver 0 54).state.count ∧
    ∀ i≥k, rail (i+d)=rail i := (driver 0 54).periodic

def current (t : Nat) := rewind rail schedule t (54-t)
def row (x : Nat) := packed rail x
def frame (d x : Nat) := packed (current d) x
def word (x d : Nat) := Decade.word x schedule d

theorem start (x : Nat) : frame 0 x=row x := by rw [frame,current,fixed];rfl

theorem finish (x : Nat) : frame 54 x=row x := rfl

theorem tick {x d : Nat} (h : Decade.Matches (schedule d) x) (l : d<54) :
    Rule30.step (frame d x)=frame (d+1) (Watched.tick (schedule d).1 x) := by
  rw [frame,frame,current,current,show 54-d=54-(d+1)+1 by omega,rewind,Decade.one _ _ _ h]

end Rule30.Quick.Seven.Sampler
