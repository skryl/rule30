import Rule30.LampStopShuttleRecord
import Rule30.LampStopShuttleEdit

/-!
Every variable physical record is the fixed encoding of its raw
observed mark at ticks 0, 10 and 60. Replacing complete records,
rather than changing the mark alone, propagates through all states
and all future alarm ticks of the corresponding unedited orbit.
-/
namespace Rule30.LampStop.Shuttle.Record
open Packet TritLatch TrackSpool
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2700000

variable {f : Loader} {l m j t : Nat} {bs : Word} {b : Bool} {i : Int}

theorem ticketAt (h : bs[j]?=some b) : (stream bs)[2*j+3]?=some b := by
  induction bs generalizing j with
  | nil => simp at h
  | cons d bs ih =>
    cases j with
    | zero => exact h
    | succ j =>
      rw [show 2*(j+1)+3=(2*j+3)+2 by omega]
      exact ih (by simpa using h)

theorem included (m j e : Nat) (q : i<206) (a : 0≤i) :
    band m j (port m (2*j+3) e+i) := by
  have u : age e≤60 := by unfold age;split <;> (try split) <;> decide
  unfold band port
  rw [middle]
  omega

theorem Family.mark (g : Family f l m) (h : bs.length=l) (u : bs[j]?=some b) (e : Nat) :
    run ((encoding f).row bs) (age e) (pin m (2*j+3) e)=b := by
  obtain ⟨s,v,q⟩ := g.same
  have a : (f bs).2=script (stream bs)++([0]++v) := by rw [q _ h];simp [commands]
  have r := mounted f bs _ a
  rw [g.len _ h] at r
  have d := shown (r _ _ (ticketAt u)) e 90 (by decide)
  rw [Nat.zero_add] at d
  rw [show (evolve (trit.command (command b)) (age e)).testBit 90=b by
    unfold age;split <;> (try split) <;> cases b <;> decide +kernel] at d
  exact d.symm

theorem Family.recover (g : Family f l m) (h : bs.length=l) (u : j<l) (e : Nat)
    (a : band m j i) :
    let y := run ((encoding f).row bs) (age e)
    y i=atTime (age e) (y (pin m (2*j+3) e)) (i-focus m j) := by
  have p := List.getElem?_eq_getElem (l:=bs) (i:=j) (by omega)
  dsimp only
  rw [g.mark h p]
  exact g.coded h p (by unfold age;split <;> (try split) <;> decide) a

def comparison (bs cs : Word) (t s : Nat) : Row :=
  let x := code.row bs
  if s<t then run x s else run (set (Shuttle.width bs.length) t 0 cs (run x t)) (s-t)

theorem exact (bs cs : Word) (q : bs.length=cs.length)
    (u : t≤60) (s : Nat) (d : t≤s) :
    comparison bs cs t s=run (code.row cs) s := by
  rw [comparison,if_neg (by omega),replace _ _ q u,←run_add,Nat.add_sub_of_le d]

theorem train (bs cs : Word) (q : bs.length=cs.length) (u : t≤60) (s : Nat) :
    pulse.fires (comparison bs cs t s) ↔
      date bs.length≤s ∧ (s-date bs.length)%17=0 ∧ Halts CTS.next CTS.halted (source cs) := by
  by_cases h : s<t
  · rw [comparison,if_pos h,Shuttle.train]
    simp [show ¬date bs.length≤s by unfold date time Shuttle.width;omega]
  rw [exact _ _ q u _ (by omega),Shuttle.train,q]

theorem verdict (bs cs : Word) (q : bs.length=cs.length) (u : t≤60) :
    (∃ s,pulse.fires (comparison bs cs t s)) ↔ Halts CTS.next CTS.halted (source cs) := by
  constructor
  · rintro ⟨s,h⟩
    exact ((train _ _ q u s).mp h).2.2
  exact fun h => ⟨date bs.length,(train _ _ q u _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem single (a c : Word) (b : Bool) (u : t≤60) :
    let bs := a++b::c
    let cs := a++(!b)::c
    (∃ s,pulse.fires (comparison bs cs t s)) ↔ ¬pulse.eventually (code.row bs) := by
  dsimp only
  rw [verdict _ _ (by simp) u,detects,halts,halts,List.count_append,List.count_append]
  cases b <;> simp [List.count_cons] <;> omega

end Rule30.LampStop.Shuttle.Record
