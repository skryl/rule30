import Rule30.CanalSpareLand

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision.Wire
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
set_option Elab.async false
variable (s : Wire) (b : Bool)

/-! Read the ordinary history from tick zero, then test a
diagnostic replacement at an arbitrary intermediate tick. -/
def Loaded (z : Row) := s.Holds b 0 (run z s.time)

theorem fitted {z : Row} (a : s.Loaded b z) :
    Coupler.Panel (run z s.contact) s.hub ∧ run z s.contact (s.hub+31)= !b := by
  rw [contact,run_add]
  exact s.transmit b s.pos a

theorem earlyClear {z : Row} (a : s.Loaded b z)
    {t : Nat} (h : t<s.contact) : ¬hit (run z t) 0 := by
  obtain ⟨_,_,_,f⟩ := Copper.clean (s.fitted b a).1.1 s.safe
  rw [show s.hub-41*↑s.links=0 by unfold hub;omega] at f
  exact f _ h

theorem normal {z : Row} (a : s.Loaded b z) :
    (Failed (run z) 0 ↔ b=true) ∧
    (b=true → First z 0 s.report ∧ Broken (run z) 0 (s.report+1)) ∧
    (b=false → ∀i, ¬hit (run z i) 0) := by
  obtain ⟨m,e⟩ := s.fitted b a
  have loc : s.hub-41*↑s.links=0 := by unfold hub;omega
  refine ⟨?_,?_,?_⟩
  · have h := Copper.inTime m (Copper.clean m.1 s.safe)
    rw [loc,e] at h
    simpa using h
  · intro r
    rw [r] at e
    have h := Copper.announce m (Copper.clean m.1 s.safe) e
    rwa [loc] at h
  intro r i
  by_cases h : i<s.contact
  · exact s.earlyClear _ a h
  rw [show i=s.contact+(i-s.contact) by omega,run_add]
  rw [r] at e
  have k := (m.block e).1 s.links (i-s.contact)
  rwa [loc] at k

def resetRun (z : Row) (t : Nat) (y : Row) (u : Nat) :=
  if u<s.time+t then run z u else run y (u-(s.time+t))

def Good (f : Nat → Row) :=
  (b=true → hit (f s.report) 0 ∧ ∀u<s.report,¬hit (f u) 0) ∧
  (b=false → ∀u,¬hit (f u) 0)

theorem diagnostics {z : Row} (a : s.Loaded b z)
    {t : Nat} (h : t<s.span) {y : Row} {d : Bool} (f : s.Holds d t y) :
    s.Good d (s.resetRun z t y) := by
  obtain ⟨m,e⟩ := s.transmit d h f
  have loc : s.hub-41*↑s.links=0 := by unfold hub;omega
  have l : s.span-t<s.links := by have g := s.safe;unfold contact at g;omega
  have w := Copper.clean m.1 l
  have j : s.report=s.time+t+(s.span-t+(72+129*s.links)) := by unfold report contact;omega
  constructor
  · intro r
    rw [r] at e
    have k := (Copper.announce m w e).1
    rw [loc] at k
    refine ⟨?_,?_⟩
    · rw [resetRun,if_neg (by omega),show s.report-(s.time+t)=s.span-t+(72+129*s.links) by omega]
      exact k.1
    intro u hu
    rw [resetRun]
    split
    · exact s.earlyClear b a (by unfold contact;omega)
    exact k.2 _ (by omega)
  intro r u
  rw [resetRun]
  split
  · exact s.earlyClear b a (by unfold contact;omega)
  by_cases k : u-(s.time+t)<s.span-t
  · obtain ⟨_,_,_,g⟩ := w
    rw [loc] at g
    exact g _ k
  rw [r] at e
  rw [show u-(s.time+t)=s.span-t+(u-(s.time+t)-(s.span-t)) by omega,run_add]
  have g := (m.block e).1 s.links (u-(s.time+t)-(s.span-t))
  rwa [loc] at g

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision.Wire
