import Rule30.PentaTollEastStrikeGridFifoCadenceMarker
import Rule30.DoubleRelayBobbinTrackLatchPattern

/-! A simultaneous pair. The first cell supplies the raw head for
advancing the schedule. With phase zero, a second simultaneous high
means exactly the terminal seed. The reader adds a calibrated delay
to the date and never divides or compares the live date or extent. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
open TrackTriplet (rest)
open ForwardLoom.Spur
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 850

variable {P w : Word} {H : Prop} {k : Nat} (a : Board P w)

def due (i : Nat) (s : Walker.Hands) :=
  a.device.P * (TrackTriplet.first w+s.elapsed+offset a.device i)
def query (i : Nat) (s : Walker.Hands) :=
  let t := due a i s
  run a.x t (a.device.tap (3*i+1)+↑t)

def hands : Nat → Walker.Hands
  | 0 => ⟨0,3*(TrackTriplet.init w).length⟩
  | i+1 =>
    let s := hands i
    Walker.advance (Latch.table P) i s (query a i s)

def tick (i : Nat) := due a i (hands a i)
def bit (i d : Nat) := run a.x (tick a i) (a.device.tap (3*i+d)+↑(tick a i))
def high (i : Nat) := i%8=0 ∧ bit a i 1=true ∧ bit a i 26=true

theorem obtainHead (h : Latch.Emitter P w H) (i : Nat) :
    query a i (a.schedule i)=(rest P w i).headD false := by
  change a.device.row (date a i+offset a.device i) (a.device.tap (3*i+1))=_
  rw [authentic a h,head]

theorem follows (h : Latch.Emitter P w H) (i : Nat) :
    hands a i=a.schedule i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g : a.look i (a.schedule i)=(rest P w i).headD false :=
      (a.read h i).trans (congrFun (TrackTriplet.valid h) i)
    rw [hands,Board.schedule,ih,obtainHead a h,g]

theorem reads (h : Latch.Emitter P w H) (i : Nat) :
    bit a i 1=(rest P w i).headD false := by
  change query a i (hands a i)=_
  rw [follows a h,obtainHead a h]

theorem second (h : Latch.Emitter P w H) (i : Nat) :
    bit a i 26=a.device.row (Rotor.Front.Pair.Compass.Queue.launch (3*i) (rest P w i)+
      offset a.device i) (a.device.tap (3*i+26)) := by
  rw [←authentic a h,bit,tick,follows a h]
  rfl

theorem enough (a : High (Latch.initial P w) k) (p : k%8=0) :
    8≤(rest P w k).length := by
  have g : Latch.Order.Guard (rest P w k) := Latch.Order.guarded P w k
  have y := TrackTriplet.invariant P w k
  change (rest P w k).head?=some true at a
  generalize rest P w k=u at *
  cases g with
  | nil => contradiction
  | low _ => simp at a
  | high v =>
    obtain ⟨b,_⟩ := y.resolve_left (by simp)
    simp only [List.length_cons] at b ⊢
    omega

theorem recognizes (h : Latch.Emitter P w H) (i : Nat) :
    high a i ↔ i%8=0 ∧ rest P w i=marker := by
  rw [high,reads a h,second a h]
  constructor
  · rintro ⟨p,q,r⟩
    have b := (TrackTriplet.high P w i).mp q
    obtain ⟨v,d⟩ := pinned h b p (enough b p)
    refine ⟨p,?_⟩
    rw [←d] at r ⊢
    cases v with
    | nil => rfl
    | cons y v =>
      rw [longer] at r
      contradiction
  rintro ⟨p,f⟩
  rw [f,start]
  exact ⟨p,rfl,rfl⟩

theorem terminal (h : Latch.Emitter P w H) (i : Nat) :
    high a i ↔ iterateSource CTS.next (Latch.initial P w) i=Latch.seed P := by
  rw [recognizes a h]
  refine ⟨?_,phase h⟩
  rintro ⟨p,g⟩
  have f : (iterateSource CTS.next (Latch.initial P w) i).phase=(Latch.seed P).phase :=
    Fin.ext ((Latch.Clock.phase h i).trans p)
  have d : (iterateSource CTS.next (Latch.initial P w) i).tape=(Latch.seed P).tape := g
  exact (show ∀x y : CTS.Config (Latch.table P),
    x.phase=y.phase → x.tape=y.tape → x=y from by
      rintro ⟨i,u⟩ ⟨j,v⟩ l z
      rw [CTS.Config.mk.injEq];exact ⟨l,z⟩) _ _ f d

theorem sound (h : Latch.Emitter P w H) (e : high a k) : H :=
  h.explicit.mp ⟨k,Latch.sample P ((terminal a h k).mp e)⟩

theorem train (h : Latch.Emitter P w H) (e : high a k) (j : Nat) :
    high a (k+j) ↔ j%40=0 := by
  rw [terminal a h,Code.plus,(terminal a h k).mp e]
  constructor
  · intro v
    exact (Latch.triple_iff P j).mp (Latch.sample P v)
  intro z
  rw [←Nat.div_add_mod j 40,z,Nat.add_zero,Latch.cycle]

theorem detection (h : Latch.Emitter P w H) (cut : Nat) :
    (∃i,cut≤i ∧ high a i) ↔ H := by
  constructor
  · rintro ⟨i,_,e⟩
    exact sound a h e
  intro y
  obtain ⟨i,f⟩ := h.stable y
  exact ⟨i+40*cut,by omega,(terminal a h _).mpr (f cut).1⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
