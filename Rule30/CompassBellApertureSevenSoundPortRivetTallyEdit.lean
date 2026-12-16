import Rule30.CompassBellApertureSevenSoundPortRivetTallyDistance

/-! The command-six occupancy and command-seven written bit
can be assigned independently in a diagnostic run. The last
assignment decides both clocks, even on stale surrounding data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

def test (x : Row) (d : Int) (g b : Bool) :=
  Meter.splice (setHead x d g) 22 (Tower.trial (setHead x d g 22) (d+6) b)

def shown (y : Nat → Row) (d : Int) (k : Nat) := read (y (time k)) d k

variable {x : Row} {d : Int} {p : Data} {m g : Bool} {y : Nat → Row}

theorem Orbit.written (h : Orbit y d m g) :
    shown y d 7=[!g] ∧ shown y d 8=(if g then [] else [true]) := by
  have e := h.contact.beat
  change [y 26 (d+4)]=_ ∧ slot (y (26+4) d) (y (26+4) (d-1))=_
  rw [h.contact.bits.2.2.2,h.law,e.1,e.2]
  cases g <;> exact ⟨rfl,rfl⟩

theorem Start.head (h : Start x d p) (g : Bool) :
    shown (setHead x d g) d 6=track g ∧
      setHead x d g 22 (d+6)=(!g) := by
  have u := h.control.assign g
  change Tally.sixth (setHead x d g 21) d=_ ∧ setHead x d g (21+1) (d+6)=_
  rw [setHead,Meter.splice.same,Meter.splice.right]
  exact ⟨u.state,u.stored⟩

theorem Start.testAfter (h : Start x d p) (g b : Bool) (t : Nat) :
    test x d g b (22+t)=setWrite x d b (22+t) := by
  have r := h.matching g 0
  rw [Nat.add_zero,setWrite,Meter.splice.same] at r
  rw [test,Meter.splice.right,setWrite,Meter.splice.right,←r]
  apply congrArg (fun z=>run z t)
  funext i
  simp only [Tower.trial]
  split <;> rfl

theorem Start.tests (h : Start x d p) (g b : Bool) :
    Orbit (test x d g b) d (unequal p) (!b) := by
  have a := h.rewritten b
  have u (t : Nat) (l : 22≤t) : test x d g b t=setWrite x d b t := by
    obtain ⟨i,rfl⟩ : ∃i : Nat,t=22+i := ⟨t-22,by omega⟩
    exact h.testAfter g b i
  refine ⟨?_,by rw [u _ (by decide)];exact a.contact,?_⟩
  · intro t l
    by_cases k : t<22
    · rw [test,Meter.splice.left k]
      exact (h.assigned g).before _ l
    rw [u _ (by omega)]
    exact a.before _ l
  intro t
  rw [u _ (by omega),u _ (by decide),a.law]

theorem Start.switched (h : Start x d p) (g b : Bool) :
    shown (test x d g b) d 6=track g ∧
      test x d g b 22 (d+6)=b ∧ shown (test x d g b) d 7=[b] ∧
      shown (test x d g b) d 8=(if b then [true] else []) := by
  have a := (h.tests g b).written
  refine ⟨?_,?_,by simpa using a.1,by cases b <;> exact a.2⟩
  · change Tally.sixth (test x d g b 21) d=_
    rw [test,Meter.splice.left (by decide)]
    exact (h.head g).1
  rw [test,Meter.splice.same,Tower.trial,if_pos rfl]

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
