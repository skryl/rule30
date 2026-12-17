import Rule30.PentaTollEastStrikeGridFifoCadenceScatter

/-! Reading clock taps from a one-bit stream. Scan east to west to
the first changed ray. The stream supplies both halves of every
comparison at later congruent ticks. Answers outside the guaranteed
band are irrelevant once the first mismatch has been reached. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackChime.Cycle (Board)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1400

abbrev Bits := Nat → Bool

structure Settings where
  program : Word
  tape : Word
  d : Nat
  R : Nat

def settings {P w : Word} (a : Board P w) : Settings := ⟨P,w,a.d,a.R⟩

def fromNumber (z : Nat) : Settings :=
  let u := scatter (Overlay.code z)
  ⟨Track.Latch.Fixed.P,Overlay.rebuild z,8+u.length,524288*Overlay.turns u⟩

theorem installed {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    fromNumber (Universal.number p s)=settings (machine p s) := rfl

namespace Settings

variable (c : Settings) (f : Bits)

def power := (TrackUniform.pack c.tape).length+1+(192*c.program.length+284)
def rate := 2^c.power
def stamp (r n : Nat) (j : Int) := scheduled j (c.power+(r+1)) (c.rate*n) 0
def read (r n : Nat) (j : Int) := f (c.stamp r n j)
def cap (r : Nat) := c.d+c.rate*2^r+2*c.R
def delta (r i : Nat) :=
  let j := (c.d:Int)-i
  c.read f r (2^r) j ^^ c.read f r 0 j
def tap (r : Nat) := (c.d:Int)-↑(Odometer.first (c.delta f r) (c.cap r))

end Settings

theorem earliest (f : Bits) (m k : Nat) (l : k≤m)
    (a : f k=true) (b : ∀i,i<k → f i=false) : Odometer.first f m=k := by
  obtain ⟨x,y,z⟩ := Odometer.first_spec f m
  rcases Nat.lt_trichotomy (Odometer.first f m) k with e|e|e
  · have := z (b _ e);omega
  · exact e
  have h : f k=false := y k e
  rw [a] at h
  contradiction

variable {P w : Word} (a : Board P w)

theorem rate : (settings a).rate=a.device.P := by
  change 2^((TrackUniform.pack w).length+1+(192*P.length+284))=(TrackUniform.gate P w).P
  rw [TrackUniform.period,TrackTriplet.ticks,Nat.pow_add]

theorem raw (r n : Nat) (j : Int) (b : a.device.tap r≤j) :
    (settings a).read (trace a.x) r n j=a.device.row n j := by
  let t := (settings a).stamp r n j
  have q : 0<t ∧ site t=j+↑t ∧ ∃v,t=(settings a).rate*n+2^((settings a).power+(r+1))*v :=
    planning _ _ _ _
  obtain ⟨_,e,v,y⟩ := q
  have z : t=a.device.P*(n+2^(r+1)*v) := by
    rw [y,Nat.pow_add,show 2^(settings a).power=a.device.P from rate a,rate a,
      Nat.mul_add,Nat.mul_assoc]
  change run a.x t (site t)=_
  rw [e,z]
  exact a.device.periodic n (r+1) v j (Int.lt_of_lt_of_le (a.device.decrease r) b)

theorem bounded (r : Nat) : a.device.distance r≤(settings a).cap r := by
  have h := a.lower r
  change (a.d:Int)-↑(a.device.distance r)≥ -↑(a.device.P*2^r:Nat)-2*↑a.R at h
  rw [Settings.cap,rate]
  change _≤a.d+a.device.P*2^r+2*a.R
  omega

theorem changed (c : Queue.Fast.Clock) (r : Nat) : c.delta r (c.distance r)=true := by
  rw [Queue.Fast.Clock.delta,show c.d-↑(c.distance r)=c.tap r from rfl]
  exact (by decide : ∀x y : Bool,x≠y → (x ^^ y)=true) _ _ (c.change r).1

theorem compare (r i : Nat) (l : i≤a.device.distance r) :
    (settings a).delta (trace a.x) r i=a.device.delta r i := by
  have t : a.device.tap r≤((settings a).d:Int)-↑i := by
    change (a.d:Int)-↑(a.device.distance r)≤(a.d:Int)-↑i
    omega
  unfold Settings.delta
  dsimp only
  rw [raw a r (2^r) _ t,raw a r 0 _ t,a.device.zero,Queue.Fast.Clock.delta]
  rfl

theorem found (r : Nat) : (settings a).tap (trace a.x) r=a.device.tap r := by
  have f : (settings a).delta (trace a.x) r (a.device.distance r)=true :=
    (compare a r _ (Nat.le_refl _)).trans (changed _ _)
  have g (i : Nat) (l : i<a.device.distance r) :
      (settings a).delta (trace a.x) r i=false := by
    rw [compare a r i (Nat.le_of_lt l)]
    exact (Odometer.first_spec (a.device.delta r) (a.device.B r)).2.1 i l
  rw [Settings.tap,earliest _ _ _ (bounded a r) f g]
  rfl

theorem fetched (r n : Nat) :
    (settings a).read (trace a.x) r n ((settings a).tap (trace a.x) r)=
      a.device.row n (a.device.tap r) := by
  rw [found,raw a _ _ _ (Int.le_refl _)]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
