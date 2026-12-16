import Rule30.TrackChimeSprintFlight
import Rule30.TrackChimeOctetLink

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! The distance to every actual eight-rule reading is large enough
for the fast two-width itinerary. The external observer still picks
the reading. This section is timing only. -/

open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Beat (Routed)
open TagRelay.Apex.Beacon.Long (test count)

variable {P w : Word} {H : Prop} {i j n : Nat} (a : Cycle.Board P w)

def distance (i : Nat) := (a.pin i-280).toNat
def delivery (i : Nat) := a.tick i+Q*hops (distance a i)
def received (t : Nat) := ∃i,a.bit i=true ∧ delivery a i=t

theorem range (h : Latch.Emitter P w H) (i : Nat) :
    D*D≤distance a i ∧ a.pin i=280+↑(distance a i) := by
  have e : 2^60≤(TrackUniform.gate P w).P := by
    rw [TrackUniform.period,TrackTriplet.ticks]
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    exact Nat.pow_le_pow_right (n:=2) (by decide) (show 60≤192*P.length+284 by omega)
  have u : 2^60≤TrackUniform.stepSize P w i :=
    Nat.le_trans e (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have v := (a.locate h i).1
  unfold D distance
  omega

theorem ordered (h : Latch.Emitter P w H) (l : i<j) :
    delivery a i<delivery a j := by
  have u := a.ordered h l
  have := monotone (d:=distance a i) (e:=distance a j) (by unfold distance;omega)
  unfold delivery Q
  omega

theorem grid (h : Latch.Emitter P w H) (i : Nat) :
    ∃m,Trio.date 0 (2*m)=delivery a i := by
  obtain ⟨m,e⟩ := a.evenGrid h 0 i
  refine ⟨delivery a i/4194304,?_⟩
  unfold Trio.date Cycle.Board.slowDelivery Cycle.Board.delivery TrackUniform.turn at e
  unfold Trio.date delivery Q
  omega

theorem phase (h : Latch.Emitter P w H) (i : Nat) :
    delivery a i%35=TrackTriplet.arrival P w (adjust w) i%35 := by
  rw [←a.aligned h 0 i]
  unfold delivery Cycle.Board.delivery Q TrackUniform.turn
  omega

theorem matching (h : Latch.Emitter P w H) :
    ∃f,Routed (TrackTriplet.pulses P w (adjust w)) (received a) f := by
  classical
  let start := TrackTriplet.arrival P w (adjust w)
  let b := delivery a
  let f := fun t => if r : ∃i,start i=t then b (Classical.choose r) else 0
  have unique (i j : Nat) (r : start i=start j) : i=j := by
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have : start i<start j := TrackTriplet.growing _ _ _ lt
      omega
    · exact eq
    have : start j<start i := TrackTriplet.growing _ _ _ gt
    omega
  have act (i : Nat) : f (start i)=b i := by
    have r : ∃k,start k=start i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos r,unique _ _ (Classical.choose_spec r)]
  refine ⟨f,?_,?_,?_⟩
  · rintro _ _ ⟨i,_,rfl⟩ ⟨j,_,rfl⟩ l
    rw [act i,act j]
    exact ordered a h (TrackTriplet.reflects l)
  · rintro _ ⟨i,_,rfl⟩
    rw [act i]
    exact phase a h i
  intro t
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [a.read h] at v
    exact ⟨_,⟨i,v,rfl⟩,act i⟩
  rintro ⟨_,⟨i,v,rfl⟩,rfl⟩
  exact ⟨i,by rw [a.read h];exact v,(act i).symm⟩

theorem detect (h : Latch.Emitter P w H) :
    TrackChime.Trio.locked (received a) ↔ H := by
  obtain ⟨_,r⟩ := matching a h
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))



theorem sameRow (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (dense : Bool) :
    let a := Octet.script q s
    (Trio.locked (received a) ↔ Halts (Two.step q) (Two.stopped q) s) ∧
    ((∃t,test count dense a.x t) ↔ Trio.locked (Trio.trace (Octet.observed a.x) 0)) :=
  ⟨detect _ (Latch.Script.correct q s),Octet.actualAlarm (Octet.liveBoard _ _) _⟩

end Rule30.TrackChime.Sprint
