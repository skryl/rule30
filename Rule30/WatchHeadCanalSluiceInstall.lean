import Rule30.WatchHeadCanalSluiceSite

/-! One idle receiver per input length. The lower target for the
inverse is always an unmodified slice of this same idle orbit.
The upper row is arbitrary. No future launch value is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open ForwardLoom.Balance (Setup keepBelow board)
open ForwardLoom.Scale (detector)
open Quick.Seven.Library.Steer.Back (repair restore)

def idle (m : Nat) := (station m).stage Flare.Back.blank
def port (m t : Nat) := (station m).point+↑((station m).ticks-t)
def attach (m t : Nat) (x : Row) := repair x t (port m t-1) (run (idle m) t)
def Fresh (m : Nat) (y : Row) (t : Nat) :=
  ∀i<port m t,y i=run (idle m) t i

variable (m t : Nat) (x : Row)

theorem attached (a : 0<t) :
    Fresh m (run (attach m t x) t) t ∧
    ∀u≤t,∀i≥port m t-↑t+↑u,run (attach m t x) u i=run x u i := by
  let y : Row := fun i => if i<port m t then run (idle m) t i else run x t i
  have z : ∀i>port m t-1,y i=run x t i := by
    intro i h
    rw [show y i=if i<port m t then _ else _ from rfl,if_neg (by omega)]
  have b : ∀i≤port m t-1,run (idle m) t i=y i := by
    intro i h
    rw [show y i=if i<port m t then _ else _ from rfl,if_pos (by omega)]
  have w : attach m t x=repair x t (port m t-1) y := by
    unfold attach
    cases t with
    | zero => omega
    | succ t => rw [repair,repair,Flare.Key.identical b]
  rw [w,(restore z).1]
  constructor
  · intro i h
    exact if_pos h
  intro u h i hi
  exact (restore z).2 _ h i (by omega)

theorem clear (a : t≤(station m).ticks) :
    Clear (run (idle m) t) (port m t) ((station m).ticks-t) := by
  have b (u : Nat) : run Flare.Back.blank u=Flare.Back.blank := by
    induction u with
    | zero => rfl
    | succ u ih => rw [run,ih];rfl
  intro i hi _
  unfold port at hi
  rw [idle,((station m).restored _).2 t a i (by omega),b]
  rfl

theorem armed :
    Setup (run (idle m) (station m).ticks) (station m).tape (station m).threshold := by
  rw [idle,((station m).restored _).1]
  exact ForwardLoom.Balance.ready ..

theorem positive : 0<(station m).point := by
  have := (station m).far
  unfold ForwardLoom.Balance.Station.point ForwardLoom.Scale.pin
  omega

theorem relay {y : Nat → Row} (a : t≤(station m).ticks)
    (h : Fresh m (y 0) t) (f : Front y (port m t) ((station m).ticks-t)) :
    let d := (station m).ticks-t
    let p := (station m).point
    (∀u≤d,¬detector.fires (y u)) ∧
    (∀i<p,y d i=run (idle m) (station m).ticks i) ∧ y d p=y 0 (port m t) := by
  let d := (station m).ticks-t
  have z : port m t-↑d=(station m).point := Int.add_sub_cancel _ _
  have b : t+d=(station m).ticks := Nat.add_sub_of_le a
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have l : ↑d<port m t := by have := positive m;omega
    rw [f.shadow h l u hu,←run_add]
    exact (station m).before _ (by omega)
  · intro i hi
    rw [f.west h d (by omega) i (by omega),←run_add,b]
  rw [←z]
  exact f.transmit h (clear m t a)

theorem stage {y : Row} (a : t≤(station m).ticks)
    (h : Fresh m (run y t) t) :
    Setup (run y (station m).ticks) (station m).tape (station m).threshold ∧
    run y (station m).ticks (station m).point=run y t (port m t) := by
  have q := relay m t a (y:=run (run y t)) h (ordinary _ _ _)
  have e : run (run y t) ((station m).ticks-t)=run y (station m).ticks := by
    rw [←run_add,Nat.add_sub_of_le a]
  dsimp only at q
  rw [e] at q
  exact ⟨keepBelow (armed m) q.2.1,q.2.2⟩

private theorem stable (s : ForwardLoom.Balance.Station) {y : Row}
    (b : Setup (run y s.ticks) s.tape s.threshold) {u : Nat} (e : u≤s.ticks) :
    ¬detector.fires (run y u) := by
  have g := b.1.1
  apply ForwardLoom.Escort.clear g _ _ e
  · have := s.far
    have := s.fits
    omega
  rw [ForwardLoom.Scale.geometry,ForwardLoom.Scale.stop]
  omega

theorem before {y : Row} (a : t≤(station m).ticks)
    (h : Fresh m (run y t) t) {u : Nat} (e : u≤(station m).ticks) :
    ¬detector.fires (run y u) :=
  stable (station m) (y:=y) (stage m t (y:=y) a h).1 e

theorem wall {y : Row} (a : t≤(station m).ticks) (h : Fresh m (run y t) t) :
    Flare.Base y (station m).edge 47 := by
  let s := station m
  have q := relay m t a (y:=run (run y t)) h (ordinary _ _ _)
  have b : Flare.Base (run y s.ticks)
      (ForwardLoom.Balance.border s.tape s.threshold)
      (ForwardLoom.Balance.phase0 s.tape s.threshold) := by
    intro i hi
    have ip : i<s.point := by
      have p : 0<s.point := positive _
      unfold ForwardLoom.Balance.border at hi
      omega
    have g := q.2.1 i ip
    rw [←run_add,Nat.add_sub_of_le a,idle,((station m).restored _).1] at g
    rw [show run y s.ticks i=_ from g]
    exact ForwardLoom.Balance.base _ _ _ i hi
  have c : Flare.Base y s.lowerEdge s.western := Flare.Back.past b
  intro i hi
  change i<s.edge at hi
  unfold ForwardLoom.Balance.Station.edge at hi
  rw [c _ (by omega)]
  change _=Flare.bit (47+(i-s.edge))
  exact Flare.same (by unfold ForwardLoom.Balance.Station.edge;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
