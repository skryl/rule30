import Rule30.ForwardLoomB75DiagonalTrace

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! Alarm starts are exact at all ordinary ticks. Once the sampled
column goes to its latched pair, the rest of the input can be ignored. -/

open Rule30.TrackChime
open Rule30.TrackChime.Trio (latch)
open Beacon.Long (test count)

def agrees (x : Row) (u : Nat → Bool) := ∀n,enable x n=true → data x n=u n

variable {f : Policy} {x : Row} {d m n t : Nat} {u : Nat → Bool}

theorem holds (p : scan f u d n=3) (l : n≤m) : scan f u d m=3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact p
  | succ k ih => rw [←Nat.add_assoc,scan,ih (by omega),f.closed]

theorem sameData (g : Armed f x d) (a : agrees x u) (n : Nat) :
    reg f x d n=scan f u d n := by
  induction n with
  | zero => rw [reg,scan,scan]
  | succ n ih =>
    rw [reg,scan,scan,←ih]
    by_cases p : reg f x d n=3
    · change f.next _ (reg f x d n) _ = _
      rw [p,f.closed,f.closed]
    rw [a n (by rw [(line g n).2,decide_eq_true p])]

theorem response (g : Armed f x d) (a : agrees x u) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃n,t=1048576*n+15679 ∧ scan f u d n=3 := by
  rw [sensor g]
  simp only [sameData g a]

theorem detected (g : Armed f x d) (a : agrees x u) (dense : Bool) :
    (∃t,test count dense x t) ↔ ∃n,scan f u d n=3 := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨n,_,q⟩ := (response g a _ _).mp p
    exact ⟨_,q⟩
  rintro ⟨n,p⟩
  exact ⟨_,(response g a _ _).mpr ⟨n,rfl,p⟩⟩

theorem repeats (g : Armed f x d) (a : agrees x u) (dense : Bool) :
    (∃j,∀n,j≤n → test count dense x (1048576*n+15679)) ↔ ∃n,scan f u d n=3 := by
  constructor
  · rintro ⟨j,p⟩
    exact (detected g a _).mp ⟨_,p j (Nat.le_refl _)⟩
  rintro ⟨j,p⟩
  exact ⟨j,fun n l => (response g a _ _).mpr ⟨n,rfl,holds p l⟩⟩

theorem alarm (g : Armed standard x d) (a : agrees x u) (dense : Bool) :
    (∃t,test count dense x t) ↔ Trio.locked (trace u d) :=
  (detected g a _).trans (recognized u d)

theorem actualAlarm (g : Armed standard x d) (dense : Bool) :
    (∃t,test count dense x t) ↔ Trio.locked (trace (data x) d) :=
  alarm g (fun _ _ => rfl) _

theorem forever (g : Armed standard x d) (a : agrees x u) (dense : Bool) :
    (∃j,∀n,j≤n → test count dense x (1048576*n+15679)) ↔ Trio.locked (trace u d) :=
  (repeats g a _).trans (recognized u d)

theorem stopped (g : Armed f x d) (n : Nat) (dense : Bool) :
    enable x n=false ↔ test count dense x (1048576*n+15679) := by
  rw [(line g n).2,watch g _ _ _ (by decide)]
  simp

end Rule30.ForwardLoom.B75.Diagonal
