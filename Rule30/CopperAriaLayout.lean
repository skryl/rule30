import Rule30.CopperAriaReturn

/-! An effective finite-patch encoding using only width and a requested rank for the geometry. It is defined on every standard Mirror input and preserves the same backgrounds. -/
namespace Rule30.Copper.Aria
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)

def target (r a b : Nat) := max (Verse.chosen a b+2) r
def cabinet (r a b : Nat) : Socket :=
  ⟨Verse.machine,target r a b,521*2^(target r a b)-Verse.number a b true,0⟩
def geometry (r m : Nat) := cabinet r (Scale.parameters m).1 (Scale.parameters m).2
def correction (r m : Nat) := shift (geometry r m) (Scale.parameters m).1 (Scale.parameters m).2

/-- Input width fixes the geometry and initialization shift for each requested rank. -/
def layout (f : Nat → Socket) (g : Nat → Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start u := (Chant.encoding (f u.length)).start (shadow (g u.length) u)
  data u := (Chant.encoding (f u.length)).data (shadow (g u.length) u)

def code (r : Nat) := layout (geometry r) (correction r)

def rig (r x y : Nat) := cabinet r (min x y) (max x y)
def delta (r x y : Nat) := shift (rig r x y) (min x y) (max x y)
def row (r x y : Nat) := (code r).row (tape x y)
def date (r x y : Nat) := launch (rig r x y) (delta r x y) (tape x y)
def value (r x y : Nat) := sensed (rig r x y) (delta r x y) (tape x y)
def clock (r x y : Nat) := carrier (rig r x y) (delta r x y) (tape x y)

variable (r x y : Nat)

theorem assembled (f : Nat → Socket) (g : Nat → Nat) (u : Word) :
    (layout f g).row u=install (f u.length) (g u.length) u :=
  Chant.installed (f u.length) (shadow (g u.length) u)

theorem installed :
    row r x y=install (rig r x y) (delta r x y) (tape x y) := by
  rw [row,code,assembled,correction,geometry,Scale.decode]
  rfl

theorem swapped : rig r x y=rig r y x ∧ delta r x y=delta r y x := by
  unfold delta rig
  rw [Nat.min_comm x y,Nat.max_comm x y]
  exact ⟨rfl,rfl⟩

theorem large : Verse.chosen (min x y) (max x y)+2≤(rig r x y).command :=
  Nat.le_max_left _ _

theorem adjusted : delta r x y%8=4 :=
  (tuned (rig r x y) (min x y) (max x y) (by have := large r x y;omega)).2

theorem supplies : run (row r x y) (rig r x y).tick (Chant.port (rig r x y))=Scale.bit x y := by
  rw [installed,delta,Scale.bit]
  have l := large r x y
  by_cases h : x≤y
  · rw [Nat.min_eq_left h,Nat.max_eq_right h] at l
    rw [Nat.min_eq_left h,Nat.max_eq_right h,decide_eq_true h]
    exact reading _ (a:=x) (b:=y) (v:=true)
      (by rcases Nat.eq_or_lt_of_le h with e|e;exact Or.inr ⟨e,rfl⟩;exact Or.inl e)
      (by omega) (by omega)
  have g := Nat.lt_of_not_ge h
  rw [Nat.min_eq_right (Nat.le_of_lt g),Nat.max_eq_left (Nat.le_of_lt g)] at l
  rw [Nat.min_eq_right (Nat.le_of_lt g),Nat.max_eq_left (Nat.le_of_lt g),decide_eq_false h]
  exact reading _ (a:=y) (b:=x) (v:=false) (Or.inl g) (by omega) (by omega)

end Rule30.Copper.Aria
