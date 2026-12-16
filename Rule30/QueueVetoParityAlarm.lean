import Rule30.QueueVetoParityRelay
import Rule30.CopperChannel

/-! A fixed continuous spatial and heartbeat detector. A
diagnostic at the reservation exchanges entire rows. The
two ordinary histories can arrive there at different ticks. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open Repetition

variable (w : Word) (b : Bool)

def due := date w b+(72+129*reserve w.length)

theorem pad : date w b<due w b := by unfold due;omega

theorem hitAt (t : Nat) :
    Watched.alarm.fires (run (start w b) t) ↔ hit (run (bare w b) t) (site w b) := by
  rw [atZero]
  simp only [start,hit,Copper.translate,Int.add_zero,Int.zero_add]

theorem rings (h : bit w b=false) : Watched.Control.First (start w b) (due w b) := by
  obtain ⟨a,c⟩ := signal w b
  have q := (Copper.announce a (Copper.clean a.1 (before w b)) (c.trans h)).1
  exact ⟨(hitAt ..).mpr q.1,fun i g e => q.2 i g ((hitAt ..).mp e)⟩

theorem quiet (h : bit w b=true) (t : Nat) : ¬Watched.alarm.fires (run (start w b) t) := by
  rw [hitAt]
  obtain ⟨a,c⟩ := signal w b
  have q := Copper.clean a.1 (before w b)
  by_cases l : t<date w b
  · obtain ⟨_,_,_,f⟩ := q
    exact f t l
  rw [show t=date w b+(t-date w b) by omega,run_add]
  exact (a.block (c.trans h)).1 _ _

theorem heartbeat : Failed (run (start w b)) 0 ↔ bit w b=false := by
  obtain ⟨a,c⟩ := signal w b
  rw [start,Copper.centered,site,Copper.inTime a (Copper.clean a.1 (before w b)),c]

theorem inverse : bit w (!b)= !bit w b := by simp [bit]

theorem exchange :
    Copper.flip (contact w b) (atSite w.length)=contact w (!b) := by
  funext i
  rw [Copper.flip]
  split
  · subst i
    rw [value,value,inverse]
  rename_i h
  cases b
  · exact same w _ h
  exact (same w _ h).symm

def diagnostic (t : Nat) := if t<date w b then run (start w b) t else
  run (Copper.flip (contact w b) (atSite w.length)) (t-date w b)

theorem swapped (u : Nat) :
    diagnostic w b (date w b+u)=run (start w (!b)) (date w (!b)+u) := by
  rw [diagnostic,if_neg (by omega),exchange,Nat.add_sub_cancel_left,contact,run_add]

theorem veto (h : bit w b=false) (t : Nat) : ¬Watched.alarm.fires (diagnostic w b t) := by
  by_cases a : t<date w b
  · rw [diagnostic,if_pos a]
    exact (rings w b h).2 _ (Nat.lt_trans a (pad w b))
  rw [show t=date w b+(t-date w b) by omega,swapped]
  exact quiet w (!b) (by rw [inverse,h];rfl) _

theorem force (h : bit w b=true) :
    Watched.alarm.fires (diagnostic w b (due w b)) ∧
    ∀ t<due w b, ¬Watched.alarm.fires (diagnostic w b t) := by
  have g := rings w (!b) (by rw [inverse,h];rfl)
  constructor
  · rw [due,swapped]
    exact g.1
  intro t l
  by_cases a : t<date w b
  · rw [diagnostic,if_pos a]
    exact quiet w b h _
  rw [show t=date w b+(t-date w b) by omega,swapped]
  exact g.2 _ (by unfold due at *;omega)

end Rule30.QueueVeto.Parity
