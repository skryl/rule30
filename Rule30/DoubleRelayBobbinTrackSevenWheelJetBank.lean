import Rule30.DoubleRelayBobbinTrackSevenWheelJetCommon

/-! First readings in source order. Each receiver is a separate unedited Rule 30 evolution. The union is an external comparison across these rows. -/
namespace Rule30.TrackChime.Seven.Wheel.Jet
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open Sprint (D Q hops)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {P v : Word} {H : Prop} (t : Duo.Tuned P) (h : Emitter P v H)
open Beacon.Long (test count)

def pace (t : Duo.Tuned P) (h : Emitter P v H) (i k : Nat) : Pace where
  toPlan := request t h i k
  behind := Int.le_of_lt (East.behind P v i k)
  near := by
    have := live_date h i
    have := East.radius P v i
    change (East.date P v i k:Int)≤2*East.site P v i k
    rw [East.site,East.tap,East.date]
    omega

theorem original (i : Nat) : (pace t h i 0).time=East.tick P v i := by
  change East.date P v i 0=_
  simp [East.date,East.delay]

def board (t : Duo.Tuned P) (h : Emitter P v H) (i : Nat) :=
  (pace t h i 0).mounted (East.row P v) (receiver true) 0

theorem ordered {i j : Nat} (l : i<j) :
    (pace t h i 0).index < (pace t h j 0).index := by
  have a := (pace t h i 0).clock
  have b := (pace t h j 0).clock
  rw [original] at a b
  have := strict (East.rising h l)
  omega

theorem first (i : Nat) :
    Diagonal.data (board t h i) (pace t h i 0).index=Duo.samples P v true i ∧
    Diagonal.enable (board t h i) (pace t h i 0).index=true :=
  ⟨((pace t h i 0).column _ _ _).1.trans (East.copy P v i 0),
    ((pace t h i 0).column _ _ _).2⟩

def bank (t : Duo.Tuned P) (h : Emitter P v H) (u : Nat) :=
  ∃i,Diagonal.data (board t h i) (pace t h i 0).index=true ∧
    1048576*(pace t h i 0).index=u

theorem routed : Routed (Duo.pulses P v true 0) (bank t h) reach := by
  refine ⟨fun _ _ l => strict l,fun _ => phaseAt _,?_⟩
  intro u
  constructor
  · rintro ⟨i,g,rfl⟩
    rw [(first t h i).1] at g
    rw [Pace.clock,original]
    exact ⟨_,(origin ..).mpr ⟨i,g,rfl⟩,rfl⟩
  rintro ⟨a,p,rfl⟩
  obtain ⟨i,g,rfl⟩ := (origin ..).mp p
  refine ⟨i,(first t h i).1.trans g,?_⟩
  rw [Pace.clock,original]

theorem result (s : ¬H → Edge.Last P v) : pairHits 4 0 (bank t h) ↔ H :=
  (pairTransport (routed t h)).trans (criterion t h s true)

theorem common {x : Row} (s : ¬H → Edge.Last P v) (a : Armed (receiver true) x)
    (g : Supplies x (bank t h)) (dense : Bool) :
    (∃u,test count dense x u) ↔ H := by
  have z : Gridded (bank t h) := by rintro _ ⟨i,_,rfl⟩;omega
  obtain ⟨u,b,e⟩ := Wheel.receive z g
  rw [detected a b,receiver,pairRecognized,e]
  exact result t h s

theorem script {n : Nat} (q : Fin n → Two.Instr (Fin n)) (c : Two.Config (Fin n)) :
    pairHits 4 0 (bank Edge.Script.tuned (Edge.Script.correct q c)) ↔
      Halts (Two.step q) (Two.stopped q) c :=
  result _ _ (Edge.Script.last q c)

end Rule30.TrackChime.Seven.Wheel.Jet
