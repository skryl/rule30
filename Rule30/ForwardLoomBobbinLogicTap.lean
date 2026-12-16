import Rule30.ForwardLoomBobbinNor
import Rule30.CompassSirenRetryTime

namespace Rule30.ForwardLoom.Bobbin.Logic

open HiddenTile.Ivy.Fifo (Word line config)

/-! A moving physical queue for arbitrary-length X/Y record arrays
and two-input logic. The re-read is a raw low/high on one ray. The
launch, address and time are selected by an external reader. -/
open Rotor.Front.Pair.Compass
open Ruler (frame)
open CTS (initial next halted)

def seed (w : Word) := (Queue.code source).row w
def q := Queue.panel source

def Visit (w : Word) (k s : Nat) := Siren.Visit source (seed w) k s

theorem real {w : Word} {k : Nat} (g : line source w k≠[]) :
    ∃ s≥k, Visit w k s := by
  obtain ⟨s,h⟩ := Siren.complete (m:=k) (Queue.ready source w) g
  exact ⟨s,(Siren.sound (Queue.ready source w) h).1,h⟩

theorem row {w : Word} {k s : Nat} (v : Visit w k s) :
    frame (seed w) s=q.deck (3*k) (line source w k) := by
  have h : (initial source w).phase=Queue.phase source 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  rw [Visit,seed,Queue.encoded] at v
  have g := (Siren.Retry.elapsed h v).1
  rw [Nat.zero_add] at g
  rw [seed,Queue.encoded]
  exact g

theorem calibrated (p : Queue.Panel) (j : Nat) (a : Bool) (v : Word) :
    p.after (p.deck j (bit a++v)) (2^j*11) (p.tap (j+4))=a := by
  have c := Siren.raw p j [] (bit a++v)
  rw [List.nil_append,show Queue.limit j []=j from rfl] at c
  have e : Queue.body (bit a++v)=(if a then 18852 else 18740)+32768*Queue.body v := by
    rw [Queue.append]
    cases a <;> rfl
  have d : 16*(Queue.body (bit a++v)/16+1)=(Queue.body (bit a++v)+1)+11 := by
    split at e <;> omega
  have l : 2^(j+4)*(Queue.body (bit a++v)/16+1)-Queue.launch j (bit a++v)=2^j*11 := by
    rw [Queue.formula,Nat.pow_add,show 2^4=16 from rfl,Nat.mul_assoc,d,
        Nat.mul_add,Nat.add_sub_cancel_left]
  dsimp only at c
  rw [l] at c
  rw [c.2,Bool.eq_iff_iff,decide_eq_true_eq]
  cases a <;> simp at e ⊢ <;> omega

def whenRead (k s : Nat) := s+q.P*(2^(3*k)*11)

def read (w : Word) (k s : Nat) :=
  run (seed w) (whenRead k s) (q.tap (3*k+4)+↑(whenRead k s))

theorem literal {w v : Word} {k s : Nat} {a : Bool} (h : Visit w k s)
    (e : line source w k=bit a++v) : read w k s=a := by
  change frame (seed w) (s+q.P*(2^(3*k)*11)) (q.tap (3*k+4))=_
  rw [Ruler.add,row h,e]
  exact calibrated q _ _ _

theorem age {w : Word} {k s : Nat} (v : Visit w k s) :
    q.P*Queue.launch 0 w+s=q.P*Queue.launch (3*k) (line source w k) := by
  have h : (CTS.initial source w).phase=Queue.phase source 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  rw [Visit,seed,Queue.encoded] at v
  have g := (Siren.Retry.elapsed h v).2
  rw [Nat.zero_add] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Logic
