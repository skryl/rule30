import Rule30.QueueDialCollisionWire

/-! Either value at the actual departure point selects the
unbounded future with that value. Early ticks never report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096

namespace Wire
variable (s : Wire) (b : Bool)

theorem prior (i : Nat) (l : i<s.contact) : ¬hit (run (s.seed b) i) 0 := by
  obtain ⟨_,_,_,f⟩ := Copper.clean (s.panel b).1 s.safe
  rw [show s.hub-41*↑s.links=0 by unfold hub;omega] at f
  exact f _ l

theorem heartbeat : Failed (run (s.seed b)) 0 ↔ b=true := by
  have h := Copper.inTime (s.panel b) (Copper.clean (s.panel b).1 s.safe)
  rw [show s.hub-41*↑s.links=0 by unfold hub;omega,s.arrives] at h
  simpa using h

theorem active : First (s.seed true) 0 s.report ∧ Broken (run (s.seed true)) 0 (s.report+1) := by
  have h := Copper.announce (s.panel true) (Copper.clean (s.panel true).1 s.safe) (s.arrives true)
  rwa [show s.hub-41*↑s.links=0 by unfold hub;omega] at h

theorem quiet (i : Nat) : ¬hit (run (s.seed false) i) 0 := by
  by_cases l : i<s.contact
  · exact s.prior _ _ l
  rw [show i=s.contact+(i-s.contact) by omega,run_add]
  have h := ((s.panel false).block (s.arrives false)).1 s.links (i-s.contact)
  rwa [show s.hub-41*↑s.links=0 by unfold hub;omega] at h

theorem announce : Watched.alarm.eventually (s.seed b) ↔ b=true := by
  simp only [Detector.eventually,atZero]
  cases b
  · exact iff_of_false (fun ⟨i,h⟩ => s.quiet i h) (by decide)
  exact iff_of_true ⟨_,s.active.1.1⟩ rfl

def trial (t : Nat) :=
  if t<s.time then run (s.seed b) t else
    run (Copper.flip (run (s.seed b) s.time) s.tip) (t-s.time)

theorem switch : Copper.flip (run (s.seed b) s.time) s.tip=s.board (!b) := by
  rw [s.installed]
  funext i
  by_cases l : i=s.tip
  · subst i;simp [Copper.flip,board,Copper.place,line,show -s.tip+s.tip=0 by omega]
  simp only [Copper.flip,if_neg l,board,Copper.place,line,if_neg (show -s.tip+i≠0 by omega)]

theorem exchange (i : Nat) (l : s.time≤i) :
    s.trial b i=run (s.seed (!b)) i := by
  rw [trial,if_neg (by omega),s.switch,←s.installed,←run_add,Nat.add_sub_of_le l]

theorem lost (i : Nat) : ¬hit (s.trial true i) 0 := by
  by_cases l : i<s.time
  · rw [trial,if_pos l]
    exact s.prior _ _ (by unfold contact;omega)
  rw [s.exchange _ _ (by omega)]
  exact s.quiet _

theorem gained : hit (s.trial false s.report) 0 ∧ ∀i<s.report,¬hit (s.trial false i) 0 := by
  constructor
  · rw [s.exchange _ _ (by unfold report contact;omega)]
    exact s.active.1.1
  intro i g
  by_cases l : i<s.time
  · rw [trial,if_pos l];exact s.prior _ _ (by unfold contact;omega)
  rw [s.exchange _ _ (by omega)]
  exact s.active.1.2 _ g

end Wire
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
