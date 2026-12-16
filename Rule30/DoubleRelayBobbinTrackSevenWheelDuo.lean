import Rule30.DoubleRelayBobbinTrackSevenWheelPair
import Rule30.DoubleRelayBobbinTrackSevenWheelLink
import Rule30.DoubleRelayBobbinTrackLatchDuoResult

/-! Accept either two-high source by the same Diagonal hardware.
The direct version uses the original dates and separate tables.
An alternative dilation uses one fixed table on both clocks. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

open DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)

variable {P v : Word} {lit : Bool} {x : Row} {H : Prop} {p : Nat → Prop}
variable {f g : Nat → Nat}


theorem aligned (t : Duo.Tuned P) (h : Emitter P v H) (lit : Bool) :
    Slots (Duo.pulses P v lit 0) lit := by
  rintro _ ⟨i,_,rfl⟩
  have m : (Rotor.Front.Pair.Compass.Queue.panel (Duo.program P)).P%1048576=0 := by
    rw [Duo.clock_size P t,show 384*P.length+476=20+(384*P.length+456) by omega,
      Nat.pow_add,show 2^20=1048576 from rfl]
    omega
  have a : TrackClock.strobes (Duo.program P) (Duo.tape v) i%1048576=0 := by
    rw [TrackClock.strobes,ForwardLoom.Spur.Walker.time,Nat.mul_mod,m,Nat.zero_mul]
  cases lit
  · simpa only [Duo.arrival,Bool.false_eq_true,↓reduceIte,Nat.zero_add] using a
  simp only [Duo.arrival,↓reduceIte,Nat.zero_add]
  rw [TrackOrigin.date (Duo.live h i),TrackOrigin.age,TrackOrigin.scale]
  have prod (r : Nat) {w : Nat} (b : w%1048576=0) : r*w%1048576=0 := by
    rw [Nat.mul_mod,b,Nat.mul_zero]
  have left := prod (Rotor.Front.Pair.Compass.Queue.launch 0 (Duo.tape v))
    (prod (2^((Duo.tape v).length+1)) m)
  rw [Nat.mul_comm (Rotor.Front.Pair.Compass.Queue.launch _ _)] at left
  have right := prod (2^((Duo.tape v).length+1)) a
  omega

def receiver (lit : Bool) := pair (Duo.left lit) (Duo.right lit)

theorem criterion (t : Duo.Tuned P) (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    (lit : Bool) :
    pairHits (Duo.left lit) (Duo.right lit) (Duo.pulses P v lit 0) ↔ H := by
  cases lit
  · exact (Duo.prepared 0 _ rfl).symm.trans (Duo.hit_iff t h s _ _)
  exact (Duo.literal 0 _ rfl).symm.trans (Duo.hit_iff t h s _ _)

theorem direct (t : Duo.Tuned P) (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    (l : ∀i j,Duo.pulses P v lit 0 i → Duo.pulses P v lit 0 j → i<j → g i≤g j)
    (a : Armed (receiver lit) x)
    (e : Supplies x (sent (Duo.pulses P v lit 0) (courier lit g))) (dense : Bool) :
    ((∃j,test count dense x j) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  have z := two a (through (aligned t h lit) l) e dense
  rwa [criterion t h s lit] at z

def pitch (lit : Bool) (t : Nat) :=
  if lit then 6*t+6291450 else 5*t+4194304

theorem pitchOrder (lit : Bool) {a b : Nat} :
    pitch lit a<pitch lit b ↔ a<b := by unfold pitch;split <;> omega

theorem pitchPhase (lit : Bool) (t : Nat) :
    (pitch lit t%7=0 ↔ t%7=Duo.left lit) ∧
    (pitch lit t%7=4 ↔ t%7=Duo.right lit) := by
  have f : (5*t+4194304)%7=(5*(t%7)+2)%7 := by
    rw [Nat.add_mod,Nat.mul_mod,show 4194304%7=2 by decide,show 5%7=5 by decide,
      Nat.mod_add_mod]
  have g : (6*t+6291450)%7=(6*(t%7)+4)%7 := by
    rw [Nat.add_mod,Nat.mul_mod,show 6291450%7=4 by decide,show 6%7=6 by decide,
      Nat.mod_add_mod]
  have a : ∀r : Fin 7,((5*r.val+2)%7=0 ↔ r.val=1) ∧
      ((5*r.val+2)%7=4 ↔ r.val=6) := by decide +kernel
  have b : ∀r : Fin 7,((6*r.val+4)%7=0 ↔ r.val=4) ∧
      ((6*r.val+4)%7=4 ↔ r.val=0) := by decide +kernel
  cases lit
  · simp only [pitch,Bool.false_eq_true,↓reduceIte,f]
    exact a ⟨t%7,by omega⟩
  simp only [pitch,↓reduceIte,g]
  exact b ⟨t%7,by omega⟩

theorem pitchSlots (h : Slots p lit) : Slots (sent p (pitch lit)) false := by
  rintro _ ⟨i,a,rfl⟩
  have b := h i a
  cases lit <;> simp only [pitch,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> omega

theorem pitchEdge {a b : Nat} (x : p a) (y : p b) :
    adjacent (sent p (pitch lit)) (pitch lit a) (pitch lit b) ↔ adjacent p a b := by
  constructor
  · rintro ⟨_,e,_,w⟩
    exact ⟨x,(pitchOrder _).mp e,y,fun t i j h =>
      w _ ((pitchOrder _).mpr i) ((pitchOrder _).mpr j) ⟨_,h,rfl⟩⟩
  rintro ⟨_,e,_,w⟩
  refine ⟨⟨_,x,rfl⟩,(pitchOrder _).mpr e,⟨_,y,rfl⟩,?_⟩
  rintro _ i j ⟨k,v,rfl⟩
  exact w _ ((pitchOrder _).mp i) ((pitchOrder _).mp j) v

theorem transformed (lit : Bool) (p : Nat → Prop) :
    pairHits 0 4 (sent p (pitch lit)) ↔ pairHits (Duo.left lit) (Duo.right lit) p := by
  constructor
  · rintro ⟨i,j,e,a,b⟩
    obtain ⟨u,x,rfl⟩ := e.1
    obtain ⟨v,y,rfl⟩ := e.2.2.1
    exact ⟨_,_,(pitchEdge x y).mp e,(pitchPhase _ _).1.mp a,(pitchPhase _ _).2.mp b⟩
  rintro ⟨i,j,e,a,b⟩
  exact ⟨_,_,(pitchEdge e.1 e.2.2.1).mpr e,(pitchPhase _ _).1.mpr a,(pitchPhase _ _).2.mpr b⟩

theorem shared (t : Duo.Tuned P) (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    (a : Armed (pair 0 4) x)
    (e : Supplies x (sent (Duo.pulses P v lit 0) (pitch lit))) (dense : Bool) :
    ((∃j,test count dense x j) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  obtain ⟨u,b,z⟩ := receive (pitchSlots (aligned t h lit)) e
  rw [detected a b,repeats a b,pairRecognized,z,transformed,criterion t h s lit]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.TrackChime.Seven.Wheel
