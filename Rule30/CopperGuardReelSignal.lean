import Rule30.CopperGuardReelPlate
import Rule30.CopperGuardReedWicket
/-! A test of !b followed by a test of !a when the first misses.
The second test is on the same physical receiver. When both miss,
the receiver is open for a third test with a yet unauthenticated input. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)

open Coupler

variable {x : Row} {A : Int} {e a b : Bool} {T k : Nat}

theorem returned (h : Ready x A e a true) :
    Head (run (run x (delay e)) 11) A ∧
    run (run x (delay e)) 11 A=(!a) := by
  have y := crop (run (run x (delay e)) 11) (A-7) 7
  have r := (word_bit (run (run x (delay e)) 11) (A-7) (show 7<8 by decide))
  rw [back h] at y r
  rw [show A-7+↑(7:Nat)=A by omega] at r
  refine ⟨⟨(rejectHead h.2 (firstValue h)).1,?_⟩,?_⟩
  · cases a <;> exact y.symm
  cases a <;> exact r.symm

theorem reopens (h : Ready x A e true true) :
    Rest (run x (delay e+22)) (A-7) := by
  rw [run_add,show 22=11+11 by decide,run_add]
  exact rejectHead (returned h).1 (returned h).2

theorem both (h : Ready x A e a b) :
    (Wicket.Ready (run x (delay e+8)) (A-7) ∧ run x (delay e+8) (A-4)=b) ∧
    (b=true → Wicket.Ready (run x (delay e+19)) (A-7) ∧ run x (delay e+19) (A-4)=a) := by
  have y := sample h.2
  rw [firstValue h,Bool.not_not] at y
  refine ⟨y,?_⟩
  intro v
  subst b
  obtain ⟨g,j⟩ := returned h
  rw [←run_add] at g j
  have z := sample g
  rw [j,Bool.not_not] at z
  exact z

theorem firstOf (h : Ready x A e a b) :
    GuardReed.onset (run x (delay e)) (A-7) 0 ↔ b=false := by
  have f : fires (run x (delay e)) (A-7) ↔ b=false := by
    rw [literal h.2,firstValue h,Bool.not_eq_true']
  exact ⟨fun j => f.mp j.1,fun v => ⟨f.mpr v,fun _ l => by omega⟩⟩

theorem nextOf (h : Ready x A e a b) :
    GuardReed.onset (run x (delay e)) (A-7) 1 ↔ b=true ∧ a=false := by
  cases b
  · have q := (firstOf h).mpr rfl
    exact ⟨fun z => False.elim (z.2 0 (by decide) q.1),fun v => by cases v.1⟩
  have w : ¬fires (run x (delay e)) (A-7) := by
    rw [literal h.2,firstValue h];decide
  have f : fires (run (run x (delay e)) 11) (A-7) ↔ a=false := by
    rw [literal (returned h).1,(returned h).2,Bool.not_eq_true']
  refine ⟨fun j => ⟨rfl,f.mp j.1⟩,fun v => ⟨f.mpr v.2,?_⟩⟩
  intro j l
  rw [show j=0 by omega]
  exact w

theorem receiver (f : Fits T A) (r : Rest (run x T) (A-7)) :
    Column.Heartbeat.breaks x (due T A+11*k) ↔ GuardReed.onset (run x T) (A-7) k := by
  rw [Column.Heartbeat.first_miss (armed f r)]
  constructor
  · intro h
    obtain ⟨j,z⟩ := earliest ((detects f r).mp ((Column.equivalence (armed f r)).mpr h.rings))
    have u := h.unique (received f r z)
    rwa [show j=k by omega] at z
  exact received f r

theorem reports (h : Ready (run x T) A e a b) (f : Fits (T+delay e) A) :
    let d := due (T+delay e) A
    (Column.Heartbeat.breaks x d ↔ b=false) ∧
    (Column.Heartbeat.breaks x (d+11) ↔ b=true ∧ a=false) := by
  have z := rest h.2
  rw [←run_add] at z
  have g := receiver (k:=0) f z
  have v := receiver (k:=1) f z
  rw [run_add] at g v
  exact ⟨g.trans (firstOf h),v.trans (nextOf h)⟩

end Rule30.Copper.GuardReel
