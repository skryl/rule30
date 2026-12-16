import Rule30.CopperGuardRetryBoard

/-!
Both run the same compiled program at the same strobe from time
zero. Every issued command, including every early copy, admits a
unique Binary move from the physical moving row on this mount.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open Queue.Binary (State Move parse)
open Queue.Fast (shape)
open GuardFork (Socket)

def board (n : Nat) (b : Bool) := sender n (input b)
def stamp (b : Bool) := Queue.Binary.elapsed program (input b)
def tick (n : Nat) (b : Bool) (i : Nat) := (socket n).period*stamp b i
def reads (n : Nat) (b : Bool) (i : Nat) (w : Word) :=
  parse (board n b) (socket n).width ((board n b).row (stamp b i)) i w=true

variable (n : Nat) (b : Bool) (i : Nat)

theorem advance :
    let c := board n b
    let t := stamp b i
    let s := current b i
    State c s t ∧ reads n b i s.tape ∧
      ∃ k, 0<k ∧ (∀ d, Move c (shape program) (c.row t) d ↔ d=k) ∧
        t+k=stamp b (i+1) ∧ State c (CTS.next s) (t+k) :=
  Queue.Binary.move (loaded n (input b)) rfl (active b (i+1))

theorem earlier {i j : Nat} (h : i<j) : tick n b i<tick n b j :=
  Nat.mul_lt_mul_of_pos_left
    (Queue.Binary.earlier (loaded n (input b)) rfl (active b j) h) (Nat.two_pow_pos _)

theorem absolute : age 0 (input b)+stamp b i=age i (current b i).tape :=
  (Queue.Binary.reaches (c:=board 0 b) rfl (active b i)).2.1

theorem launch (l : i≤count n) :
    (board n b).row (stamp b i) ((board n b).tap (i+1))=
      (clock n).row (bias n+age i (current b i).tape) ((clock n).tap (i+1)) := by
  rw [board,view _ _ _ _ (by omega),entry,Nat.add_assoc,absolute]

theorem sync : stamp false (count n)=(socket n).elapsed := by
  change age (count n) (current false (count n)).tape-age 0 (input false)=_
  rw [low];rfl

theorem time : tick n false (count n)=(socket n).tick := by rw [tick,sync];rfl

theorem normal (u : Bool) (v : Word) (e : (current b (count n)).tape=u::v) :
    (board n b).row (stamp b (count n)) ((socket n).ray)=u := by
  have f := launch n b (count n) (Nat.le_refl _)
  rw [e,show bias n=phase (clock n) (count n) from rfl,
    calibrated _ _ (by unfold count;omega),board,tap _ _ _ (Nat.le_refl _)] at f
  exact f

theorem quietEarlier : tick n true (count n)<(socket n).tick := by
  rw [←time,tick,tick]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  have u := absolute true (count n)
  have v := absolute false (count n)
  have e : age (count n) [true,false,false,false] <
      age (count n) (Siren.flag++payload n) := by
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [Queue.Binary.appended,show body [true,false,false,false]=16 from rfl,
      show body Siren.flag=21 from rfl];omega
  rw [high,gap] at u
  rw [low] at v
  omega

end Rule30.Copper.GuardRetry
