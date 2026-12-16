import Rule30.TrackChimeSpindlePick

namespace Rule30.TrackChime.Spindle
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! One branch reaches the terminal singleton. The other
stabilizes in phase one on 0001001000 and never reaches it. -/

open Weave (Machine)
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def state (b : Bool) := (Latch.machine P).state (false,core b)
def fixedWord : Word := [false,false,false,true,false,false,true,false,false,false]

theorem terminal : state false 16=(false,[false]) := by decide +kernel
theorem live : state true 11=(true,fixedWord) := by decide +kernel
theorem steady (i : Nat) : state true (11+i)=(true,fixedWord) := by
  induction i with
  | zero => exact live
  | succ i ih =>
    rw [←Nat.add_assoc,state,Machine.state,←state,ih]
    rfl

theorem safe (i : Nat) : 2≤(state true i).2.length := by
  by_cases a : i<11
  · exact (by decide +kernel : ∀k : Fin 11,2≤(state true k.val).2.length) ⟨i,a⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [steady]
  decide

theorem early (m : Nat) (b : Bool) (i : Nat)
    (e : ((Latch.machine P).state (false,word m b) i).2.length=1) :
    depth m<i := by
  have q := large m
  have a := Latch.wide P (false,word m b) i
  rw [e,Nat.mul_one] at a
  change (word m b).length≤2^i at a
  rw [size] at a
  apply Nat.lt_of_not_ge
  intro v
  have h : 2^i≤scale m := Nat.pow_le_pow_right (by decide) v
  omega

theorem latch (m : Nat) (b : Bool) :
    (∃i,((Latch.machine P).state (false,word m b) i).2.length=1) ↔ b=false := by
  constructor
  · rintro ⟨i,u⟩
    cases b
    · rfl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (early m true i u))
    rw [Machine.advance,(compact m true).1,←state] at u
    have := safe j
    omega
  rintro rfl
  refine ⟨depth m+16,?_⟩
  rw [Machine.advance,(compact m false).1,←state,terminal]
  rfl

theorem source (m : Nat) (b : Bool) : Latch.Emitter P (word m b) (b=false) := by
  apply Latch.Edge.of_unit _ (latch m b)
  intro h
  have t := size m b
  have := large m
  rw [h,List.length_nil] at t
  omega

theorem late {m j : Nat} {b : Bool} (e : Triple (Latch.initial P (word m b)) j) :
    440*scale m≤j+10 := by
  have a : (Latch.initial P (word m b)).tape.length=440*scale m := by
    change (Weave.input _).length=_
    rw [Weave.length,size]
    omega
  by_cases l : j<(Latch.initial P (word m b)).tape.length
  · rw [←a]
    exact (Triple.cross (Triple.first _) e.1 e.2.1 l).2
  omega

theorem physical (m : Nat) (b : Bool) :
    Welcome.seen (install m b) ↔ ∃j,Triple (Latch.initial P (word m b)) j :=
  (seen m b).trans (source m b).explicit.symm

end Rule30.TrackChime.Spindle
