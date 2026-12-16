import Rule30.CouplerTideTime

/-! The only sending row is the first true empty state, or in
the other layout the final singleton zero. The local test for
a missing high is identical in both layouts. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

open Column.Heartbeat (intact lost breaks pulse incompatible)

def eligible (n : Nat) (empty b : Bool) (i : Nat) :=
  (source n b i).tape=expected empty ∧ live program (tape n b) i

def alarm (n : Nat) (empty : Bool) := date n empty+Dispatch.delay (date n empty)

variable (n : Nat) (empty b : Bool)

theorem qualification (i : Nat) :
    eligible n empty b i ↔ b=true ∧ i=rank n empty := by
  constructor
  · rintro ⟨q,g⟩
    cases empty
    · have u : halted (source n b (i+1)) := by
        rw [step,halted,next,q]
        rfl
      obtain ⟨v,l⟩ := (halting n b _).mp u
      have d : ¬halted (source n b i) := by rw [halted,q];decide
      rw [halting] at d
      have a : i<finish n := Nat.lt_of_not_ge (fun r => d ⟨v,r⟩)
      refine ⟨v,?_⟩
      rw [show rank n false=last n from rfl]
      unfold finish last at *
      omega
    have u : halted (source n b i) := q
    obtain ⟨v,l⟩ := (halting n b _).mp u
    have d : i≤finish n := Nat.le_of_not_gt (fun h =>
      g _ h ((halting n b _).mpr ⟨v,Nat.le_refl _⟩))
    exact ⟨v,Nat.le_antisymm d l⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨reached n empty,available n true _ (fun _ => (enough n empty).2)⟩

theorem opened (t : Nat) :
    Key.event (run (board n empty b) t) ↔ t=date n empty := by
  rw [board,Dispatch.unique,launch]

theorem sent (t : Nat) :
    Dispatch.send (run (board n empty b) t) ↔
      ∃ i,eligible n empty b i ∧ t=atTick n b i := by
  have p := physical n empty b
  unfold board pin at p
  rw [board,Dispatch.sent _ _ _ _ _ _ (enough n empty).1,launch,p]
  simp only [qualification]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,⟨rfl,rfl⟩,(actual n empty).symm⟩
  rintro ⟨i,⟨rfl,rfl⟩,rfl⟩
  exact ⟨actual n empty,rfl⟩

theorem active :
    breaks (board n empty true) (alarm n empty) ∧
    ∀ t<alarm n empty,run (board n empty true) t 2=pulse t := by
  rw [alarm,board,←launch]
  exact Dispatch.stop _ _ _ _ _ (enough n empty).1

theorem quiet :
    intact (board n empty false) ∧ ∀ t,run (board n empty false) t 2=pulse t := by
  rw [board,ages]
  have z := Dispatch.perpetual seed (offset n) (rank n empty) (base n true)
    (duration n empty) (enough n empty).1
  exact ⟨z.1,z.2.1⟩

theorem detector : (∃ t,lost (board n empty b) t) ↔ ends n b := by
  rw [choice]
  cases b
  · refine iff_of_false ?_ (by decide)
    rintro ⟨t,h⟩
    apply incompatible h
    have v := (quiet n empty).1 (t-11)
    rwa [Nat.sub_add_cancel h.1] at v
  exact iff_of_true ⟨_,(active n empty).1.1⟩ rfl

theorem pair : Column.detects (board n empty b) ↔ ends n b := by
  have a : Armed (board n empty b) (site 0) :=
    Dispatch.ready _ _ _ _ _ _ (enough n empty).1
  rw [Column.equivalence a,←Column.Heartbeat.event a,detector]

end Rule30.Coupler.Tide
