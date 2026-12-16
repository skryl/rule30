import Rule30.TrackChimeFrostFlightRibbonBoot

/-! No table of station positions or phases is necessary if
the reader can also inspect a calibration region on the same
evolving row. Depth is measured at 2F. Phase starts at 3F. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

def depth (i : Nat) := singleton.distance (3*i+1)

def cell (x : Row) (e : Int) (t d : Nat) := run x t (e+↑t-↑d)

def Found (x : Row) (e : Int) (i d : Nat) :=
  0<d ∧ cell x e (2*unitAt i) d=true ∧
    ∀j,0<j → j<d → cell x e (2*unitAt i) j=false

def FirstHigh (x : Row) (e : Int) (i d h : Nat) :=
  cell x e (3*unitAt i+h) (d-1)=true ∧
    ∀t,t<h → cell x e (3*unitAt i+t) (d-1)=false

def Station (x : Row) (e : Int) (i d h : Nat) :=
  Found x e i d ∧ FirstHigh x e i d h

theorem raw (w : Word) (t d : Nat) (l : 0<d) :
    cell (row w) (edge w) t d=Ruler.frame spark t (15-↑d) := by
  have y := wing w t (-(d:Int)) (by omega)
  rw [Ruler.frame,show edge w+ -↑d+↑t=edge w+↑t-↑d by omega] at y
  exact y

theorem hit (w : Word) (i : Nat) :
    Found (row w) (edge w) i (depth i) := by
  have e := Short.odd singleton (3*i+1) 1 (by decide)
  rw [show singleton.P=1 from rfl,Nat.one_mul,Nat.mul_one,Nat.pow_succ,
    Nat.mul_comm (2^(3*i)) 2] at e
  change Pulse.Signal spark (2*unitAt i) (15-↑(depth i)) true at e
  have l : 0<depth i := positive _
  refine ⟨l,?_,fun j z g => ?_⟩
  · rw [raw w _ _ l,e.1,edgeSpark.2 _ (by omega)];rfl
  rw [raw w _ _ z,e.2 _ (by omega),edgeSpark.2 _ (by omega)]

theorem reflection (w : Word) (i s : Nat) :
    cell (row w) (edge w) (3*unitAt i+s) (depth i-1)=
      Stencil.ray spark (Stencil.offset i) (unitAt i+s) 0 := by
  have d : 2*Stencil.lead i+2≤depth i := (Stencil.range i).1
  have y := Stencil.repetition i (unitAt i+s)
  rw [show unitAt i+s+2*unitAt i=3*unitAt i+s by omega,Stencil.normalized,Stencil.normalized] at y
  rw [raw w _ _ (by omega),←y,Stencil.ray]
  have h : Stencil.offset i=15-↑(depth i) := rfl
  rw [h]
  congr 1 <;> omega

theorem light (w : Word) (i : Nat) :
    FirstHigh (row w) (edge w) i (depth i) (Stencil.lead i) := by
  have h := Stencil.oneHigh (Stencil.nearest i).1
  refine ⟨?_,fun t l => ?_⟩
  · rw [reflection];exact h.1
  rw [reflection];exact h.2 t l

theorem measure (w : Word) (i d h : Nat) :
    Station (row w) (edge w) i d h ↔ d=depth i ∧ h=Stencil.lead i := by
  constructor
  · rintro ⟨⟨p,q,r⟩,s⟩
    obtain ⟨a,b,c⟩ := hit w i
    have e : d=depth i := by
      by_cases g : d<depth i
      · rw [c _ p g] at q;contradiction
      by_cases k : depth i<d
      · rw [r _ a k] at b;contradiction
      omega
    subst d
    obtain ⟨u,v⟩ := light w i
    refine ⟨rfl,?_⟩
    by_cases l : h<Stencil.lead i
    · have := s.1;rw [v _ l] at this;contradiction
    by_cases y : Stencil.lead i<h
    · rw [s.2 _ y] at u;contradiction
    omega
  rintro ⟨rfl,rfl⟩
  exact ⟨hit w i,light w i⟩

end Rule30.TrackChime.Frost.Flight.Ribbon
