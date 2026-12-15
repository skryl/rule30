import Rule30.CompassGrowthCounterScaleOne

/-!
A fresh source from any finite nonempty row. Observe the real
nearest-one addresses at two early ticks. The observer need
retain just the resulting geometry for the next two legs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
open Ruler (frame add same front)
open HeadContact (Train)

theorem twice {z : Row} {a : Int} {p : Nat}
    (h : ∀ i≥a, frame z p i=z i) :
    ∀ i≥a-1, frame z (2*p) i=z i := by
  intro i hi
  rw [Nat.two_mul,add]
  by_cases b : frame z p i=z i
  · have f : ∀ j≥i, frame z p j=z j := by
      intro j hj
      by_cases e : i=j
      · rw [←e];exact b
      exact h _ (by omega)
    exact (same f p i (Int.le_refl _)).trans b
  have r : Rightmost (frame z p) z i := ⟨b,fun j hj => h _ (by omega)⟩
  exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ (front r p).1 b

structure Ready (z : Row) (s : Int) : Prop where
  edge : Center.Edge z s
  high : ∀ i>0, z i=false

variable {z : Row} {s : Int} (h : Ready z s)

theorem single : Ready Rule30.Counter.one 0 :=
  ⟨Center.single,fun i hi => by simp [Rule30.Counter.one,show i≠0 by omega]⟩

theorem Ready.after (h : Ready z s) (t : Nat) :
    Ready (frame z t) (s-2*↑t) := by
  have a := h.edge.after t
  refine ⟨⟨?_,?_⟩,(Pulse.dark h.high t).2⟩
  · rw [frame,show s-2*↑t+↑t=s-↑t by omega];exact a.1
  intro i hi
  rw [frame];exact a.2 _ (by omega)

theorem Ready.stable (h : Ready z s) (n : Nat) :
    ∀ i≥ -(n:Int), frame z (2^n) i=z i := by
  induction n with
  | zero =>
    intro i hi
    have g := Pulse.dark h.high 1
    rw [show (2:Nat)^0=1 from rfl]
    by_cases e : i=0
    · rw [e];exact g.1
    rw [g.2 _ (by omega),h.high _ (by omega)]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm,show -(↑(n+1:Nat):Int)= -↑n-1 by omega]
    exact twice ih

def Ready.train (h : Ready z s) : Train where
  seed := z
  site := s
  period := 2^(-s).toNat
  active := Nat.pow_pos (by decide)
  start := h.edge
  ready i l := h.stable _ _ (by omega)

def budget (m : Nat) := max 1 ((5*m+3)/4)
def level (m : Nat) := 4*budget m+2

def Ready.board (h : Ready z s) (m : Nat) : Tally.Board where
  e := h.train
  i := level m
  room := by have := (h.train.bounds (level m)).1;unfold level budget at *;omega

def Ready.track (h : Ready z s) (m : Nat) : Track where
  d := ⟨h.board m,0,Nat.zero_le _⟩
  n := budget m
  room := by
    have := (h.train.bounds (level m)).1
    change 2*budget m≤(h.train.distance (level m)-3)/2
    unfold level at *
    omega

/-- Only numbers, no stored row. -/
structure Key where
  mass : Nat
  site : Int
  period : Nat
  active : Int
  aux : Int

def Key.finish (a : Key) := ((a.site-a.active).toNat-3)/2+1
def Key.lag (a : Key) := ((a.site-a.aux).toNat-3)/2+1-a.finish+1

def scan (u : Row) (s : Int) (p : Nat) :=
  s-↑(Odometer.first (fun j => u (s-1-↑j)) (2*p-2)+1:Nat)

def pause (s : Int) (m : Nat) := 2^(-s).toNat*2^level m
def calibrate (z : Row) (s : Int) (m : Nat) : Key :=
  let p := pause s m
  ⟨m,s,p,scan (frame z p) s p,scan (frame z (2*p)) s (2*p)⟩

theorem scanned (e : Train) (i : Nat) :
    scan (frame e.seed (e.spacing i)) e.site (e.spacing i)=e.ray i := by
  rw [scan,Train.ray,Train.distance,Odometer.Clock.tap,e.state]
  rfl

def Ready.key (h : Ready z s) (m : Nat) : Key :=
  let q := h.track m
  ⟨m,s,q.period 0,q.ray 0,q.aux 0⟩

theorem Ready.calibrated (h : Ready z s) (m : Nat) :
    calibrate z s m=h.key m := by
  have b : 2*pause s m=h.train.spacing (level m+1) := ((h.track m).d.double 0).symm
  have f : scan (frame z (pause s m)) s (pause s m)=(h.track m).ray 0 :=
    scanned h.train (level m)
  have g : scan (frame z (2*pause s m)) s (2*pause s m)=(h.track m).aux 0 := by
    rw [b];exact scanned h.train _
  rw [calibrate,f,g]
  rfl

theorem Ready.finished (h : Ready z s) (m : Nat) :
    (h.key m).finish=(h.track m).finish 0 := by
  change ((s-(s-↑(h.train.distance (level m)))).toNat-3)/2+1=_
  rw [show (s-(s-↑(h.train.distance (level m)))).toNat=h.train.distance (level m) by omega]
  rfl

theorem Ready.arrival (h : Ready z s) (m : Nat) :
    (h.key m).lag=Stop.Wave.lag (h.track m) := by
  rw [Key.lag,h.finished]
  change ((s-(s-↑(h.train.distance (level m+1)))).toNat-3)/2+1-(h.track m).finish 0+1=_
  rw [show (s-(s-↑(h.train.distance (level m+1)))).toNat=h.train.distance (level m+1) by omega]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
