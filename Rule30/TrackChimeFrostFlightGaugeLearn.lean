import Rule30.TrackChimeFrostFlightGaugePhase

/-! Every third extension, starting with the second, supplies
a station. A return on the older marks starts its calibration.
Record the first high immediately east of the new mark. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Epoch (x : Row) (e : Int) (i t d : Nat) (q : List Nat) :=
  Layer x e t (d::q) ∧ q.length=3*i+1

def Rise (x : Row) (e : Int) (d a b : Nat) :=
  a≤b ∧ cell x e b (d-1)=true ∧ ∀u,a≤u → u<b → cell x e u (d-1)=false

def Learn (x : Row) (e : Int) (i d : Nat) (q : List Nat) (a b : Nat) :=
  ∃t,Epoch x e i t d q ∧ Return x e q.tail t a ∧ Rise x e d a b

theorem schedule (w : Word) (i t d : Nat) (q : List Nat) :
    Epoch (Ribbon.row w) (Ribbon.edge w) i t d q ↔
    t=2*unitAt i ∧ d=Ribbon.depth i ∧ q=taps (3*i+1) := by
  have p : 2^(3*i+1+1)/2=2*unitAt i := by
    rw [Nat.pow_succ,Nat.pow_succ,unitAt];omega
  rw [Epoch,layers,List.length_cons]
  constructor
  · rintro ⟨⟨u,v⟩,l⟩
    rw [l,taps,List.cons.injEq] at u
    rw [l,p] at v
    exact ⟨v,u⟩
  rintro ⟨rfl,rfl,rfl⟩
  rw [size,p]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem high (w : Word) (i b : Nat) :
    Rise (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i) (3*unitAt i) b ↔
    b=3*unitAt i+Stencil.lead i := by
  obtain ⟨l,m⟩ := Ribbon.light w i
  have q : ∀u,3*unitAt i≤u → u<3*unitAt i+Stencil.lead i →
      cell (Ribbon.row w) (Ribbon.edge w) u (Ribbon.depth i-1)=false := by
    intro u h g
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    exact m t (by omega)
  constructor
  · rintro ⟨x,y,z⟩
    by_cases p : b<3*unitAt i+Stencil.lead i
    · rw [q _ x p] at y;contradiction
    by_cases p : 3*unitAt i+Stencil.lead i<b
    · rw [z _ (by omega) p] at l;contradiction
    omega
  rintro rfl;exact ⟨by omega,l,q⟩

theorem learned (w : Word) (i d : Nat) (q : List Nat) (a b : Nat) :
    Learn (Ribbon.row w) (Ribbon.edge w) i d q a b ↔
      d=Ribbon.depth i ∧ q=taps (3*i+1) ∧ a=3*unitAt i ∧ b=a+Stencil.lead i := by
  have m : 2*unitAt i+2^(3*i)=3*unitAt i := by unfold unitAt;omega
  have y : (taps (3*i+1)).tail=taps (3*i) := rfl
  constructor
  · rintro ⟨t,g,u,v⟩
    obtain ⟨rfl,rfl,rfl⟩ := (schedule ..).mp g
    rw [y,returns,m] at u
    subst a
    exact ⟨rfl,rfl,rfl,(high ..).mp v⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨_,(schedule ..).mpr ⟨rfl,rfl,rfl⟩,?_,(high ..).mpr rfl⟩
  rw [y,returns,m]

end Rule30.TrackChime.Frost.Flight.Gauge
