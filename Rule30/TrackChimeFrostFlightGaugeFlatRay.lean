import Rule30.TrackChimeFrostFlightGaugeSplitResult

namespace Rule30.TrackChime.Frost.Flight.Gauge.Flat
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-! Constancy on a speed-one ray is an exact zero test for its
entire eastern interval. No assumption on the initial row. -/

def Still (x : Row) (t : Nat) (j : Int) (n : Nat) :=
  ∀u,u≤n → Ruler.frame x (t+u) j=Ruler.frame x t j

def Dark (x : Row) (t : Nat) (j : Int) (n : Nat) :=
  ∀u,u≤n → Ruler.frame x (t+u) j=false

theorem dark (x : Row) (t : Nat) (j : Int) (n : Nat) :
    Dark x t j n ↔ Ruler.frame x t j=false ∧ Still x t j n := by
  constructor
  · intro f
    exact ⟨f 0 (by omega),fun u a => (f _ a).trans (f 0 (by omega)).symm⟩
  rintro ⟨a,b⟩ u l
  exact (b u l).trans a

theorem adjacent (x : Row) (t : Nat) (j : Int) :
    Ruler.frame x (t+1) j=Ruler.frame x t j ↔
    Ruler.frame x t (j+1)=false ∧ Ruler.frame x t (j+2)=false := by
  rw [Ribbon.forward]
  cases Ruler.frame x t j <;> cases Ruler.frame x t (j+1) <;>
    cases Ruler.frame x t (j+2) <;> decide

theorem both (x : Row) (t : Nat) (j : Int) (n : Nat) :
    Still x t j (n+1) ↔ Dark x t (j+1) n ∧ Dark x t (j+2) n := by
  constructor
  · intro h
    have a (u : Nat) (b : u≤n) := (adjacent x (t+u) j).mp
      ((h (u+1) (by omega)).trans (h u (by omega)).symm)
    exact ⟨fun u b => (a u b).1,fun u b => (a u b).2⟩
  rintro ⟨a,b⟩ u h
  induction u with
  | zero => rfl
  | succ u ih =>
    exact ((adjacent ..).mpr ⟨a u (by omega),b u (by omega)⟩).trans (ih (by omega))

theorem interval (x : Row) (t : Nat) (j : Int) (n : Nat) :
    Still x t j n ↔ ∀k:Int,j<k → k≤j+2*↑n → Ruler.frame x t k=false := by
  induction n generalizing j with
  | zero =>
    constructor
    · intro _ k h l;omega
    intro _ u l
    rw [show u=0 by omega,Nat.add_zero]
  | succ n ih =>
    rw [both,dark,dark,ih,ih]
    constructor
    · rintro ⟨⟨a,_⟩,⟨b,f⟩⟩ k g h
      by_cases m : k=j+1
      · rw [m,a]
      by_cases l : k=j+2
      · rw [l,b]
      exact f k (by omega) (by omega)
    intro f
    exact ⟨⟨f _ (by omega) (by omega),fun k h l => f _ (by omega) (by omega)⟩,
      f _ (by omega) (by omega),fun k h l => f _ (by omega) (by omega)⟩

def span (d : Nat) := (d-1)/2

def Stable (x : Row) (e : Int) (d t : Nat) :=
  ∀u,u≤span d → cell x e (t+u) d=cell x e t d

def Clear (x : Row) (e : Int) (d t : Nat) :=
  ∀p:Nat,0<p → p<d → cell x e t p=false

theorem reference (w : Word) (d t n : Nat) (p : 0<d) :
    (∀u,u≤n → cell (Ribbon.row w) (Ribbon.edge w) (t+u) d=
      cell (Ribbon.row w) (Ribbon.edge w) t d) ↔ Still spark t (15-↑d) n := by
  simp only [Still,Ribbon.raw _ _ _ p]

theorem clear (w : Word) (d t : Nat) (h : 3≤d) :
    Stable (Ribbon.row w) (Ribbon.edge w) d t ↔
    Clear (Ribbon.row w) (Ribbon.edge w) d t := by
  rw [Stable,reference _ _ _ _ (by omega),interval]
  unfold span
  constructor
  · intro f p a b
    rw [Ribbon.raw _ _ _ a]
    by_cases y : p=1
    · rw [y,show 15-↑(1:Nat)=(15:Int)+(-1) by omega,
        Ribbon.shallow _ _ (.inl rfl),←Ribbon.shallow t (-2) (.inr rfl)]
      exact f _ (by omega) (by omega)
    exact f _ (by omega) (by omega)
  intro f k a b
  have g := f (15-k).toNat (by omega) (by omega)
  rw [Ribbon.raw _ _ _ (by omega),show 15-↑(15-k).toNat=k by omega] at g
  exact g

end Rule30.TrackChime.Frost.Flight.Gauge.Flat
