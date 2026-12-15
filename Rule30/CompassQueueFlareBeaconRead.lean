import Rule30.CompassQueueFlareBeaconSource
import Rule30.CompassQueueFlareBeaconAlarm
import Rule30.CompassQueueFlareLateContact

/-! The raw reader observes three genuine Queue transitions,
including an append from the first generated one. Only the
positive launch reaches its marked phase at the comparison time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Pulse (Word)
open Focus.Path (state elapsed)
open Fast (Clock shape)
open Ruler (frame)

variable (k : Nat) (b : Bool)

theorem raw (i : Nat) : (clock k b).RawReport [1,1,k,0] 3 i 0 ↔
    (target k).marked (state (program k) (input b) i) := by
  rw [←shapeEq]
  exact ((clock k b).rawMarkedStep (p:=target k) (loaded k b)
    ((clock k b).start (w:=input b) rfl) i).symm

theorem observer : (∃ i,(clock k b).RawReport [1,1,k,0] 3 i 0) ↔ b=true := by
  rw [←source]
  exact exists_congr fun i => raw k b i

theorem earlierRaw (i : Nat) (l : i<3) : ¬(clock k b).RawReport [1,1,k,0] 3 i 0 := by
  rw [raw]
  exact (path k b i l).2

theorem transitions (i : Nat) (l : i<3) :
    let n := elapsed (program k) (input b) i
    let s := state (program k) (input b) i
    let c := clock k b
    c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,c.RawMove [1,1,k,0] (c.row n) d ↔ d=t) ∧
      n+t=elapsed (program k) (input b) (i+1) ∧ c.State (CTS.next s) (n+t) := by
  rw [←shapeEq]
  exact Focus.Path.move (loaded k b) rfl (fun j h => (path k b j (by omega)).1)

theorem marked : (clock k b).Mark 4 3 ((clock k b).row (count k b)) ↔ b=true := by
  rw [←qualifies]
  exact ((clock k b).mark (p:=target k) ⟨9,by rw [third];rfl,
    by rw [third];exact age k b⟩).symm

theorem physical :
    alarm.fires (run (board k b) (2*count k b)) ↔
    (clock k b).Mark 4 3 ((clock k b).row (count k b)) := by
  rw [marked]
  cases b
  · exact iff_of_false (silent k _) (by decide)
  rw [scheduled,contact]

theorem clear (s : Nat) (l : s<2*count k b) : ¬alarm.fires (run (board k b) s) := by
  cases b
  · exact silent k s
  rw [scheduled] at l
  exact before k true s l

theorem endFrame :
    (clock k true).row (count k true)=frame (board k true) (ticks k) := by
  rw [Clock.row,show (clock k true).P=2 from rfl,scheduled]
  rfl

theorem readsHead :
    (clock k true).row (count k true) ((clock k true).tap 10)=true ∧
    Key.polarity (clock k true) 9=true := by
  have e : (clock k true).E+count k true=launch 9 (true::zeros k) := age k true
  have u : (clock k true).row (count k true) ((clock k true).tap 10)=true := by
    rw [endFrame,frame,middle,data]
  exact ⟨u,((Key.head e).mpr rfl).symm.trans u⟩

theorem actual :
    (clock k true).parse (frame (board k true) (ticks k)) 9 (true::zeros k)=true := by
  rw [←endFrame]
  exact ((clock k true).parsed (n:=count k true)
    (j:=9) (u:=true::zeros k) (age k true) ..).mpr ⟨rfl,rfl⟩

def damaged : Row :=
  fun i => Copy.flip (run (board k true) (ticks k)) 6 (i+↑(ticks k))

theorem veto : ¬(clock k true).Mark 4 3 (damaged k) := by
  have r := Late.editedFrame (clock k true) (count k true) 9
  rw [show (clock k true).P=2 from rfl,scheduled,
    show 9+1=10 from rfl,middle] at r
  have e : damaged k=Late.damaged (clock k true) (count k true) 9 := r
  rw [e]
  rintro ⟨j,u,_,p⟩
  exact Late.disarm (c:=clock k true) (n:=count k true) (j:=9)
    (w:=zeros k) (age k true) j u p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
