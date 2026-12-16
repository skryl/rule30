import Rule30.CanalSpareReport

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

/-! Single-cell veto at launch. In the open flight interval the
two leading cells are redundant. Replacing the pair tests OR. -/
def pairAt (t : Nat) (x : Row) (u v : Bool) : Row := fun i =>
  if i=s.lead t then u else if i=s.lead t+1 then v else x i

theorem pins (t : Nat) (x : Row) (u v : Bool) :
    s.pairAt t x u v (s.lead t)=u ∧ s.pairAt t x u v (s.lead t+1)=v ∧
    ∀i,i≠s.lead t → i≠s.lead t+1 → s.pairAt t x u v i=x i := by
  refine ⟨by rw [pairAt,if_pos rfl],by rw [pairAt,if_neg (by omega),if_pos rfl],?_⟩
  intro i l r
  rw [pairAt,if_neg l,if_neg r]

variable {z : Row}

theorem response (a : s.Loaded b z) (t : Nat) (h : t<s.span) (u v : Bool) :
    s.Good (u || v) (s.resetRun z t (s.pairAt t (run z (s.time+t)) u v)) := by
  obtain ⟨g,k,l⟩ := s.pins t (run z (s.time+t)) u v
  apply s.diagnostics b a h
  refine s.leading b (t:=t) ?_ (x:=run z (s.time+t)) (fun i j => l i (by omega) (by omega)) ?_
  · rw [run_add]
    exact (s.flightState b a _ h).1
  rw [g,k]

def cutLead (z : Row) (t : Nat) :=
  s.resetRun z t (Copper.flip (run z (s.time+t)) (s.lead t))

theorem duplicate (a : s.Loaded b z) (e : run z s.time (s.lead 0)=b)
    {t : Nat} (p : 0<t) (h : t<s.span) :
    run z (s.time+t) (s.lead t)=b ∧ run z (s.time+t) (s.lead t+1)=b := by
  rw [run_add]
  obtain ⟨_,u,v⟩ := s.flightState b a t h
  exact ⟨u.trans e,v p⟩

theorem eraseLead (a : s.Loaded true z) (e : run z s.time (s.lead 0)=true)
    {t : Nat} (p : 0<t) (h : t<s.span) :
    run z (s.time+t) (s.lead t)=true ∧ s.Good true (s.cutLead z t) := by
  obtain ⟨l,r⟩ := s.duplicate true a e p h
  refine ⟨l,s.diagnostics true a h ?_⟩
  apply s.leading true (x:=run z (s.time+t))
  · rw [run_add]
    exact (s.flightState true a _ h).1
  · intro i hi
    rw [Copper.flip,if_neg (by omega)]
  rw [Copper.flip,if_pos rfl,Copper.flip,if_neg (by omega),l,r]
  rfl

theorem toggle (a : s.Loaded b z) (e : run z s.time (s.lead 0)=b)
    (u : run z s.time (s.lead 0+1)=false) :
    s.Good (!b) (s.cutLead z 0) := by
  apply s.diagnostics b a s.pos
  refine s.leading b (x:=run z s.time) a ?_ ?_
  · intro i hi
    rw [Copper.flip,if_neg (by omega),Nat.add_zero]
  rw [Nat.add_zero,Copper.flip,if_pos rfl,Copper.flip,if_neg (by omega),e,u,Bool.or_false]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision.Wire
