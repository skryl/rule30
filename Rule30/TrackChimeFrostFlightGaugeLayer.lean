import Rule30.TrackChimeFrostFlightGaugeMask

/-! Grow the active list at each first joint return to its
initial values. No depth or date table is supplied. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

theorem counted (w : Word) (r s k t : Nat) :
    Count (Ribbon.row w) (Ribbon.edge w) (taps r) s k t ↔ t=s+k*2^r := by
  induction k generalizing t with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    constructor
    · intro g;cases g;rfl
    rintro rfl;exact .zero
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    constructor
    · intro g
      cases g with
      | next a y => rw [(returns ..).mp y,(ih _).mp a]
    rintro rfl
    exact .next ((ih _).mpr rfl) ((returns ..).mpr rfl)

def Nearest (x : Row) (e : Int) (t d : Nat) :=
  0<d ∧ cell x e t d=true ∧ ∀j,0<j → j<d → cell x e t j=false

inductive Layer (x : Row) (e : Int) : Nat → List Nat → Prop
  | initial : Layer x e 0 []
  | extend {s t ds d} : Layer x e s ds → s<t →
      Return x e ds 0 t → Nearest x e t d → Layer x e t (d::ds)

theorem nearest (w : Word) (r d : Nat) :
    Nearest (Ribbon.row w) (Ribbon.edge w) (2^r) d ↔ d=singleton.distance r := by
  have p := positive r
  have g := Short.odd singleton r 1 (by decide)
  rw [show singleton.P=1 from rfl,Nat.one_mul,Nat.mul_one] at g
  change Pulse.Signal spark (2^r) (15-↑(singleton.distance r)) true at g
  have z : Nearest (Ribbon.row w) (Ribbon.edge w) (2^r) (singleton.distance r) := by
    refine ⟨p,?_,fun j a b => ?_⟩
    · rw [Ribbon.raw _ _ _ p,g.1,edgeSpark.2 _ (by omega)];rfl
    rw [Ribbon.raw _ _ _ a,g.2 _ (by omega),edgeSpark.2 _ (by omega)]
  constructor
  · rintro ⟨l,h,y⟩
    by_cases a : d<singleton.distance r
    · rw [z.2.2 _ l a] at h;contradiction
    by_cases b : singleton.distance r<d
    · have := y _ p b;rw [z.2.1] at this;contradiction
    omega
  rintro rfl;exact z

theorem layers (w : Word) (ds : List Nat) (t : Nat) :
    Layer (Ribbon.row w) (Ribbon.edge w) t ds ↔ ds=taps ds.length ∧ t=2^ds.length/2 := by
  constructor
  · intro g
    induction g with
    | initial => exact ⟨rfl,rfl⟩
    | @extend s t u d _ _ y z ih =>
      have f : Return (Ribbon.row w) (Ribbon.edge w) (taps u.length) 0 t := ih.1 ▸ y
      have m : t=2^u.length := by rw [(returns ..).mp f,Nat.zero_add]
      rw [m] at z
      rw [List.length_cons,taps,Nat.pow_succ]
      exact ⟨by rw [List.cons.injEq];exact ⟨(nearest ..).mp z,ih.1⟩,by omega⟩
  rintro ⟨a,rfl⟩
  have build (r : Nat) : Layer (Ribbon.row w) (Ribbon.edge w) (2^r/2) (taps r) := by
    induction r with
    | zero => exact .initial
    | succ r ih =>
      have := Nat.two_pow_pos r
      rw [taps,Nat.pow_succ,show 2^r*2/2=2^r by omega]
      exact .extend ih (by omega) ((returns ..).mpr (by omega)) ((nearest ..).mpr rfl)
  have v := build ds.length
  rw [←a] at v;exact v

end Rule30.TrackChime.Frost.Flight.Gauge
