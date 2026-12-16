import Rule30.CopperWeftSlice

/-! The disjoint initial masks act on a shared moving three-state register. A fixed receiver sees the final state. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

open Rotor.Front.Pair.Compass.Queue.Flare (rings first)

def owner (l : Nat) (i : Int) := sector (coast (count 0 l)) i 0 l
def board (u : Script) (b : State) := row (padded 0 u) b
def date (l : Nat) := 5434*count 0 l

theorem strip (u : Script) : (padded 0 u).length=count 0 u.length := by
  simpa using size 0 u

theorem isolated (i : Int) (b : State) (u v : Script) (l : u.length=v.length)
    (h : u[owner u.length i]?=v[owner u.length i]?) :
    board u b i=board v b i := by
  have e := selected (coast (count 0 u.length)) i 0 u v l h
  have q : base (padded 0 u)=base (padded 0 v) := by rw [base,base,front,front,strip,strip,l]
  unfold board
  by_cases g : i<atSite (base (padded 0 u))
  · rw [lower _ _ _ g,lower _ _ _ (by rw [←q];exact g),strip,strip,←l]
    split
    · rfl
    exact e
  rw [higher _ _ _ (by omega),higher _ _ _ (by rw [←q];omega),q]

def tick (l : Nat) := 78*count 0 l
def place (l k : Nat) := 8+13*(209*↑(count 0 l)-3*↑(count 0 k) : Int)

theorem read (u v : Script) (b : State) :
    let i := place (u++v).length u.length
    let y := run (board (u++v) b) (tick u.length)
    y (i+4)=decide (u.foldl applyTo b=.first) ∧ y (i+2)=decide (u.foldl applyTo b=.third) := by
  have p := current (padded 0 u) (padded (count 0 u.length) v) (packet _ b)
  rw [←concat,effect,strip] at p
  dsimp only at p
  have g := congrArg List.length (concat 0 u v)
  rw [List.length_append,strip,strip] at g
  have z : atSite (front (coast (padded 0 (u++v)).length) (padded (count 0 u.length) v))=
      place (u++v).length u.length := by
    rw [strip]
    unfold place atSite site front coast
    omega
  rw [strip] at z
  rw [z,strip] at p
  exact p

theorem alarm (u : Script) (b : State) :
    (u.foldl applyTo b=.first → first (board u b) (date u.length+16)) ∧
    (u.foldl applyTo b≠.first → ¬rings (board u b)) := by
  have p := time (padded 0 u) b
  rw [effect,strip] at p
  exact p

end Rule30.Copper.Weft
