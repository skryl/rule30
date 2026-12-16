import Rule30.QueueVetoSwellRaw

/-! On each ordinary halting orbit the six-tick report comes
strictly after the first empty command's own physical appointment.
All live commands are earlier. A live orbit has commands and
physical reads at arbitrarily late ticks. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)

def endRank (a b : Bool) := if a then (if b then 5 else 4) else 3
def tickAt (a b : Bool) (k : Nat) := 1+(stamp a b k).date

variable (a b : Bool)

theorem finalTape (h : answer a b=true) :
    tape a b (endRank a b)=[] ∧ ∀k<endRank a b,tape a b k≠[] := by
  have e : tape a b (endRank a b)=[] ∧ ∀k : Fin (endRank a b),tape a b k.val≠[] := by
    cases a <;> cases b <;> first | contradiction | decide +kernel
  exact ⟨e.1,fun k g => e.2 ⟨k,g⟩⟩

theorem finalDate (h : answer a b=true) :
    tickAt a b (endRank a b)=1+Needle.base (endRank a b) (endRank a b) := by
  obtain ⟨e,g⟩ := finalTape a b h
  rw [tickAt,appointment _ _ _ g,e]
  simp [Needle.book,Needle.pack]

theorem afterEmpty (h : answer a b=true) :
    tickAt a b (endRank a b)+5<report a b false := by
  rw [finalDate _ _ h]
  cases a <;> cases b <;> first | contradiction | decide

theorem ordered {k n : Nat} (l : k<n) (f : ∀v<n,tape a b v≠[]) :
    tickAt a b k<tickAt a b n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have g := order a b n (f n (by omega))
    have e : tickAt a b n<tickAt a b (n+1) :=
      Nat.add_lt_add_left (Nat.lt_trans g.1 g.2) 1
    by_cases z : k=n
    · rwa [z]
    exact Nat.lt_trans (ih (by omega) (fun v d => f v (by omega))) e

theorem afterReads (h : answer a b=true) (k : Nat) (g : tape a b k≠[]) :
    tickAt a b k+5<report a b false := by
  have e := finalTape a b h
  have u : k<endRank a b := by
    rcases Nat.lt_trichotomy k (endRank a b) with d|d|d
    · exact d
    · rw [d,e.1] at g;contradiction
    exact False.elim (Veil.earlier_live _ _ _ g _ d e.1)
  have f := ordered a b u e.2
  have q := afterEmpty a b h
  omega

theorem nonempty (h : answer a b=false) (k : Nat) : tape a b k≠[] := by
  intro g
  exact Bool.false_ne_true (h.symm.trans ((halts a b).mp ⟨k,g⟩))

theorem later (h : answer a b=false) (k : Nat) : k<tickAt a b k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    have z := ordered a b (Nat.lt_succ_self k) (fun v _ => nonempty a b h v)
    exact Nat.lt_of_le_of_lt ih z

end Rule30.QueueVeto.Swell
