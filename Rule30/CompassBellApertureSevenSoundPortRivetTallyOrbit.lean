import Rule30.CompassBellApertureSevenSoundPortRivetTallyPulse

/-! Ordinary runs and two optional interventions share one
postcondition at tick 26. No later ticks require intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

def setHead (x : Row) (d : Int) (g : Bool) :=
  Meter.splice (run x) 21 (Tower.trial (run x 21) (d+5) g)
def setWrite (x : Row) (d : Int) (b : Bool) :=
  Meter.splice (run x) 22 (Tower.trial (run x 22) (d+6) b)

structure Orbit (y : Nat → Row) (d : Int) (m g : Bool) : Prop where
  before : ∀t<26,Lower (y t) d (8+t)
  contact : Contact (y 26) d m g
  law : ∀t,y (26+t)=run (y 26) t

variable {x : Row} {d : Int} {p : Data}

theorem Start.ordinary (h : Start x d p) : Orbit (run x) d (unequal p) (unequal p) :=
  ⟨fun _ l=>(h.contact.1.1 _ l).1,h.contact.2,fun _=>run_add _ _ _⟩

theorem Start.assigned (h : Start x d p) (g : Bool) :
    Orbit (setHead x d g) d (unequal p) g := by
  obtain ⟨a,b⟩ := (h.control.assign g).contact
  refine ⟨?_,?_,?_⟩
  · intro t l
    by_cases u : t<21
    · rw [setHead,Meter.splice.left u]
      exact (h.receives.1 _ u).1
    obtain ⟨k,rfl⟩ : ∃k : Nat,t=21+k := ⟨t-21,by omega⟩
    rw [setHead,Meter.splice.right]
    exact (a.1 k (by omega)).1.phase (by omega)
  · rw [show 26=21+5 by decide,setHead,Meter.splice.right]
    exact b
  intro i
  rw [show 26=21+5 by decide,setHead,Nat.add_assoc,Meter.splice.right,Meter.splice.right,run_add]

theorem Start.matching (h : Start x d p) (g : Bool) (t : Nat) :
    setWrite x d (!g) (22+t)=setHead x d g (22+t) := by
  rw [setWrite,Meter.splice.right,setHead,show 22+t=21+(1+t) by omega,
    Meter.splice.right,run_add]
  change run _ _=run (Rule30.step (Tower.trial (run x 21) (d+5) g)) t
  rw [h.control.wire]
  rfl

theorem Start.rewritten (h : Start x d p) (b : Bool) :
    Orbit (setWrite x d b) d (unequal p) (!b) := by
  have a := h.assigned (!b)
  have r (t : Nat) (l : 22≤t) : setWrite x d b t=setHead x d (!b) t := by
    obtain ⟨k,rfl⟩ : ∃k : Nat,t=22+k := ⟨t-22,by omega⟩
    simpa using h.matching (!b) k
  refine ⟨?_,?_,?_⟩
  · intro t l
    by_cases u : t<22
    · rw [setWrite,Meter.splice.left u]
      exact h.ordinary.before _ l
    rw [r _ (by omega)]
    exact a.before _ l
  · rw [r _ (by decide)]
    exact a.contact
  intro t
  rw [r _ (by omega),r _ (by decide),a.law]

theorem Start.sites (h : Start x d p) :
    run x 21 (d+5)=unequal p ∧ run x 22 (d+6)=(!unequal p) ∧
      run x 26 (d+4)=(!unequal p) :=
  ⟨h.control.values.2.2.2.1,h.control.stored,h.contact.2.bits.2.2.2⟩

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
