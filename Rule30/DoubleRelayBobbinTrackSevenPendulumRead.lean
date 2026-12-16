import Rule30.DoubleRelayBobbinTrackSevenPendulumLogic
import Rule30.DoubleRelayBobbinTrackSevenSpareLocal

/-! Exactly one stationary report start at a fixed delay after
each second endpoint on the physically sampled even-turn stream. -/
namespace Rule30.TrackChime.Seven.Pendulum
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase)
open Spare (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Spare (Match Often)

def stream (x : Row) := Wheel.trace (mask (data x))
def Gridded (q : Nat → Prop) := ∀t,q t → t%2097152=0
def Supplies (x : Row) (q : Nat → Prop) :=
  ∀n,data x (2*n)=true ↔ q (2097152*n)

variable {a b : Nat} {x : Row} {p q : Nat → Prop} {f : Nat → Nat}
    {F : Nat → Nat → Prop}

theorem measured (g : Armed a b x) (d : a≠b) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃i j,Match a b (stream x) i j ∧ t=j+1064255 := by
  rw [firing g d]
  constructor
  · rintro ⟨n,e,h,v,i,l,m,r,w⟩
    have hi : mask (data x) (2*n)=true := by rw [mask,if_pos (by omega)];exact h
    exact ⟨_,_,⟨(Wheel.edge ..).mpr ⟨m,l,hi,w⟩,r,v⟩,by unfold Wheel.date;omega⟩
  rintro ⟨i,j,⟨e,r,v⟩,z⟩
  obtain ⟨i,_,rfl⟩ := e.1
  obtain ⟨j,_,rfl⟩ := e.2.2.1
  obtain ⟨u,l,h,w⟩ := (Wheel.edge ..).mp e
  have m : j%2=0 := by
    apply Classical.byContradiction
    intro f
    rw [mask,if_neg f] at h
    contradiction
  obtain ⟨n,rfl⟩ : ∃n,j=2*n := ⟨j/2,by omega⟩
  rw [mask,if_pos (by omega)] at h
  exact ⟨n,by unfold Wheel.date at z;omega,h,v,i,l,u,r,w⟩

theorem own (g : Armed a b x) (d : a≠b) (dense : Bool) :
    (∃t,test count dense x t) ↔ Wheel.pairHits a b (stream x) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,j,u,_⟩ := (measured g d dense t).mp h
    exact ⟨i,j,u⟩
  rintro ⟨i,j,h⟩
  exact ⟨j+1064255,(measured g d dense _).mpr ⟨i,j,h,rfl⟩⟩

theorem receive (l : Gridded q) (e : Supplies x q) : stream x=q := by
  funext t
  apply propext
  constructor
  · rintro ⟨i,h,rfl⟩
    have m : i%2=0 := by
      apply Classical.byContradiction
      intro f
      rw [mask,if_neg f] at h
      contradiction
    obtain ⟨n,rfl⟩ : ∃n,i=2*n := ⟨i/2,by omega⟩
    rw [mask,if_pos (by omega)] at h
    rw [show Wheel.date (2*n)=2097152*n by unfold Wheel.date;omega]
    exact (e n).mp h
  intro h
  have z := l _ h
  obtain ⟨n,rfl⟩ : ∃n,t=2097152*n := ⟨t/2097152,by omega⟩
  exact ⟨2*n,by rw [mask,if_pos (by omega)];exact (e n).mpr h,by unfold Wheel.date;omega⟩

theorem read (g : Armed a b x) (d : a≠b) (r : Wheel.Routed p q f)
    (l : Gridded q) (e : Supplies x q) (dense : Bool) :
    (∃t,test count dense x t) ↔ Wheel.pairHits a b p := by
  rw [own g d,receive l e,Wheel.pairTransport r]

theorem roles (g : Armed a b x) (d : a≠b) (r : Wheel.Runs a b p q F)
    (l : Gridded q) (e : Supplies x q) (dense : Bool) :
    (∃t,test count dense x t) ↔ Wheel.pairHits a b p := by
  rw [own g d,receive l e,r.exact d]

theorem retry (g : Armed a b x) (d : a≠b) (r : Wheel.Runs a b p q F)
    (l : Gridded q) (e : Supplies x q) (dense : Bool) (h : Often a b p) (n : Nat) :
    ∃t,n≤t ∧ test count dense x t := by
  obtain ⟨i,j,s,m⟩ := h.forward r d n
  have := m.1.2.1
  rw [←receive l e] at m
  exact ⟨j+1064255,by omega,(measured g d dense _).mpr ⟨i,j,m,rfl⟩⟩

end Rule30.TrackChime.Seven.Pendulum
