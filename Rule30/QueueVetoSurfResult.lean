import Rule30.QueueVetoSurfParse

/-! The bare stationary alarm is unchanged for arbitrarily long
payloads on the same orbit as genuine generated contacts, writing,
readback and unbounded growth. The payload affects the surviving
computation, never which programs survive the opening. -/
namespace Rule30.QueueVeto.Surf
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)
open Swell (endRank alarm)

variable (a b : Bool) (w : Word)

theorem diagnostic (i j : Bool) :
    heard (sensor (row a b w) (plan a b i j)) ↔
      Halts CTS.next CTS.halted (second a b w (a ^^ i) (b ^^ j)) :=
  ((preserved a b w).truth i j).trans (continuation _ _ _ _ _).symm

theorem ordinary :
    sensor (row a b w) (plan a b false false)=fun t => run (row a b w) t 6 := by
  funext t
  rw [sensor,Tidepool.Watch.natural _ _ (Swell.inactive a b)]

theorem exactAlarm : alarm (row a b w) ↔ Halts CTS.next CTS.halted (initial a b w) := by
  rw [alarm,←ordinary,(preserved a b w).truth,halts]
  simp [expected]

theorem finalTape (h : answer a b=true) :
    tape a b w (endRank a b)=[] ∧ ∀k<endRank a b,tape a b w k≠[] := by
  have e : tape a b w (endRank a b)=[] ∧ ∀k : Fin (endRank a b),tape a b w k.val≠[] := by
    cases a <;> cases b <;> first | contradiction | refine ⟨rfl,?_⟩
    all_goals
      rintro ⟨_|_|_|_|_|k,l⟩ <;> first | (unfold endRank at l;simp at l <;> omega) | (intro e;cases e)
  exact ⟨e.1,fun k g => e.2 ⟨k,g⟩⟩

theorem sameEmpty (h : answer a b=true) :
    1+(stamp a b w (endRank a b)).date=Swell.tickAt a b (endRank a b) := by
  obtain ⟨e,g⟩ := finalTape a b w h
  rw [Swell.finalDate _ _ h,appointment _ _ _ _ g,e]
  simp [Needle.book,Needle.pack]

theorem afterEmpty (h : answer a b=true) :
    First (fun n => run (row a b w) n 6) (report a b false) ∧
    1+(stamp a b w (endRank a b)).date+5<report a b false := by
  rw [←ordinary,sameEmpty _ _ _ h]
  exact ⟨(preserved a b w).first _ _ (by simpa [expected]),Swell.afterEmpty a b h⟩

theorem silent (h : answer a b=false) (n : Nat) : run (row a b w) n 6=tone n := by
  have f := (preserved a b w).quiet false false (by simpa [expected]) n
  rwa [ordinary] at f

theorem later (h : answer a b=false) (k : Nat) : k≤(stamp a b w k).date := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have u := order a b w k (live a b w h k)
    exact Nat.lt_of_le_of_lt ih (Nat.lt_trans u.1 u.2)

theorem integrated :
    (alarm (row a b w) ↔ Halts CTS.next CTS.halted (initial a b w)) ∧
    (∀k,tape a b w k≠[] →
      run (row a b w) (1+(stamp a b w k).date) (rank a b w k+↑(1+(stamp a b w k).date:Nat))=
        (tape a b w k).head?.getD false) ∧
    (¬alarm (row a b w) → ∀n,n+8≤11*(tape a b w (n+2)).length ∧ n≤(stamp a b w n).date) ∧
    (alarm (row a b w) →
      First (fun t => run (row a b w) t 6) (report a b false) ∧
      tape a b w (endRank a b)=[] ∧ 1+(stamp a b w (endRank a b)).date+5<report a b false) := by
  refine ⟨exactAlarm a b w,heads a b w,?_,?_⟩
  · intro g
    have h : answer a b=false := by
      cases p : answer a b
      · rfl
      exact False.elim (g ((exactAlarm a b w).mpr ((halts a b w).mpr p)))
    exact fun n => ⟨liveGrowth a b w h n,later a b w h n⟩
  intro g
  have h := (halts a b w).mp ((exactAlarm a b w).mp g)
  exact ⟨(afterEmpty _ _ _ h).1,(finalTape _ _ _ h).1,(afterEmpty _ _ _ h).2⟩

end Rule30.QueueVeto.Surf
