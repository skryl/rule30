import Rule30.ForwardLoomBobbinHorizon
import Rule30.CompassQueueFlareResendRiseRoute
import Rule30.CompassQueueFlareResendDrainResult

namespace Rule30.ForwardLoom.Bobbin.Machine

open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Resend (opened)
open Resend.Rise (Chain sealedAt)
open Column.Heartbeat (intact)

/-- Two separately timed physical copies at an entrance the orbit
may have built during the run. The predicate uses no detector. -/
def retry (x : Row) (n : Nat) :=
  ∃ k t j r s : Nat, Chain x n k t ∧ opened (run x t) (site (n+k)) j ∧
    t+(11*j+9)≤r ∧ r<s ∧
    Resend.Train.packet (run x r) (site (n+k)) ∧
    Resend.Train.packet (run x s) (site (n+k)) ∧ (s-r)%11≠0

/-- A quiet computation may keep building entrances forever, or it
may form a protecting flank before the gate opens. -/
def protectedRun (x : Row) (n : Nat) :=
  (∀ k, ∃ t, Chain x n k t) ∨
    ∃ k t j, Chain x n k t ∧ (∀ r<j, ¬ opened (run x t) (site (n+k)) r) ∧
      sealedAt (run x t) (n+k) j

theorem retry_rings {x : Row} {n : Nat} (h : retry x n) : rings x := by
  obtain ⟨_,_,_,_,_,c,g,l,b,u,v,d⟩ := h
  obtain ⟨i,_,f⟩ := c.retry g l b u v d
  exact (Column.Heartbeat.event c.source.ready.armed).mp ⟨i,f.1⟩

theorem protected_quiet {x : Row} {n : Nat} (h : protectedRun x n) : ¬rings x := by
  rcases h with a|⟨k,t,j,c,p,z⟩
  · obtain ⟨_,c⟩ := a 0
    exact (Column.Heartbeat.exact_clock c.source.ready.armed).mp (Resend.Rise.indefinite a)
  intro g
  obtain ⟨i,h⟩ := c.signal.mp g
  by_cases l : i<11*j+9
  · have v := Resend.Rise.stage c.rest (t:=i) (fun r b d => p r (by omega) d.1)
    exact v.1.quiet (by unfold site;omega) (by unfold site;omega) h
  have v := Rounds.persist z (i-(11*j+9))
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact v.1.quiet (by unfold gate;omega) (by unfold gate;omega) h

/-- The source may be a different cyclic list and only the compiler
image needs to be wired. All references to an alarm are conclusions. -/
structure Wire (p : CTS.Program) (e : Encoding) (n : Nat) (w : Word) : Prop where
  ready : Port.Rest (e.row w) (site n)
  send : Halts CTS.next CTS.halted (CTS.initial p w) → retry (e.row w) n
  idle : ¬Halts CTS.next CTS.halted (CTS.initial p w) → protectedRun (e.row w) n

variable {p : CTS.Program} {e : Encoding} {n : Nat} {w : Word}

theorem Wire.correct (a : Wire p e n w) :
    Halts CTS.next CTS.halted (CTS.initial p w) ↔ Column.detects (e.row w) := by
  rw [Column.equivalence a.ready.ready.armed]
  exact ⟨fun h => retry_rings (a.send h), fun g => Classical.byContradiction
    fun h => protected_quiet (a.idle h) g⟩

theorem Wire.spatial (a : Wire p e n w) :
    Halts CTS.next CTS.halted (CTS.initial p w) ↔ Prefix.alarm.eventually (e.row w) := by
  rw [a.correct,Column.equivalence a.ready.ready.armed,Prefix.hears]

theorem Wire.quiet (a : Wire p e n w) :
    ¬Halts CTS.next CTS.halted (CTS.initial p w) ↔ intact (e.row w) := by
  rw [a.spatial,Prefix.hears,Column.Heartbeat.exact_clock a.ready.ready.armed]

/-- A local reduction for any table, on precisely the required image.
Effectivity of f and e must also be checked at each application. -/
theorem transfer (goal : Word → Prop) (f : Word → Word)
    (compiles : ∀ y, goal y ↔ Halts CTS.next CTS.halted (CTS.initial p (f y)))
    (wired : ∀ y, Wire p e n (f y)) (y : Word) :
    (goal y ↔ Column.detects ((precode e f).row y)) ∧
    (goal y ↔ Prefix.alarm.eventually ((precode e f).row y)) ∧
    (¬goal y ↔ intact ((precode e f).row y)) := by
  rw [installed,compiles y]
  exact ⟨(wired y).correct,(wired y).spatial,(wired y).quiet⟩

/-- Bobbin only needs coverage on the X/Y image used by the reduction. -/
theorem bobbin (goal : Word → Prop) (f : Word → Word)
    (compiles : ∀ y, goal y ↔ Fifo.Depth.stops (f y))
    (wired : ∀ y, Wire source e n (Fifo.compiled (f y))) (y : Word) :
    goal y ↔ Prefix.alarm.eventually
      ((precode e (fun u => Fifo.compiled (f u))).row y) :=
  (transfer (p:=source) goal (fun u => Fifo.compiled (f u))
    (fun z => (compiles z).trans (Fifo.equivalent (f z)).symm) wired y).2.1

/-- The interface has an unedited witness at every station depth.
These are the two inputs of Drain, not yet the general Bobbin tape. -/
theorem drain (n : Nat) (b : Bool) :
    Wire Resend.Drain.program (Resend.Drain.code n) n (Resend.Drain.input b) := by
  refine ⟨?_,?_,?_⟩
  · rw [Resend.Drain.placed]
    exact Resend.Drain.rest n b
  · intro h
    have t := (Resend.Drain.classification b).mp h
    subst b
    rw [Resend.Drain.placed]
    have a := Resend.Drain.retry n
    exact ⟨0,0,2,226,272,.start (Resend.Drain.rest n false),
      Resend.Drain.started n,by decide,by decide,a.1,a.2.2.1,by decide⟩
  · intro h
    have t : b=true := by
      cases b
      · exact False.elim (h ((Resend.Drain.classification false).mpr rfl))
      rfl
    subst b
    rw [Resend.Drain.placed]
    exact .inr ⟨0,0,0,.start (Resend.Drain.rest n true),by intros;omega,Resend.Drain.shield n⟩

end Rule30.ForwardLoom.Bobbin.Machine
