import Rule30.CompassBellCrestGridSeparate
import Rule30.WatchHeadCanalSplit

/-!
Align one 13-tick strobe with every binary command, independently
of both operands and the clock height. An inert suffix in the
initial source pass adjusts its duration using only h and m.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Pace
open Pulse (Word)
open Queue.Tower.Sentry.Canal.Compare.Split (offset)

def X := token 36 7
def pad (h m : Nat) := 43*(offset h+m)-epoch h/36
def port (h m : Nat) := 12*(offset h+m)

theorem enough (h m : Nat) : epoch h+36*pad h m=15+129*port h m := by
  have b : epoch h<129*offset h := Queue.Tower.Sentry.Canal.Compare.Split.enough h
  have q : epoch h%36=15 := (capBound _ _ _).2
  unfold pad port;omega

theorem inert (k : Nat) : Block start start (copies X k) [] := by
  induction k with
  | zero => exact stay _
  | succ k ih => exact (show Block start start X [] by unfold Block;decide +kernel).append ih

structure Job where
  input : Input
  age : 0<input.h

namespace Job
variable (a : Job)
def seed := a.input.seed++copies X (pad a.input.h a.input.m)
def testAt := 15+129*port a.input.h a.input.m
def atStep := state a.seed
abbrev hit := a.input.hit

theorem arrived :
    Trip a.seed (a.testAt-15) (tape 0 (walk a.input.h a.input.data) (expand a.input.h [true])) := by
  let h := a.input.h-1
  have e : a.input.h=h+1 := by have := a.age;unfold h;omega
  let k := pad a.input.h a.input.m
  let v : Word := [true]
  have z := trip ((moves h a.input.data v).append (inert k))
  rw [List.append_nil] at z
  have w := z.join (reaches h (half false a.input.data) (grow v))
  rw [List.length_append,tapeLength,Split.size,show X.length=36 from rfl,length,growth] at w
  have q := (capBound h a.input.data.length (2*v.length)).1
  have g : a.testAt=cap (h+1) a.input.data.length v.length+36*k := by
    rw [←e,a.input.span]
    exact (enough _ _).symm
  rw [cap] at g
  have y : a.seed=tape (h+1) a.input.data v++copies X k := by
    rw [←e];rfl
  have u : walk a.input.h a.input.data=walk h (half false a.input.data) := by
    rw [e,walk]
  have l : expand a.input.h [true]=expand h (grow v) := by rw [e];rfl
  rw [y,u,l]
  rw [show a.testAt-15=36*(3^(h+1)+a.input.data.length+v.length)+k*36+
    (cap h a.input.data.length (2*v.length)-15) by omega]
  exact w

theorem first (p : a.hit) : First a.seed a.testAt := by
  have g := a.input.projected
  rw [if_pos p] at g
  have z := a.arrived.arrive (terminal _ _ g)
  rwa [Nat.sub_add_cancel (show 15≤a.testAt by unfold testAt;omega)] at z

theorem quiet (p : ¬a.hit) : Silent a.seed := by
  have g := a.input.projected
  rw [if_neg p] at g
  apply a.arrived.silent
  apply (trip (finalStep _ _ g)).silent
  exact endless _ (by rw [growth,expanded];have := Nat.two_pow_pos a.input.h;simp;omega)

theorem verdict : accepts a.seed ↔ a.hit := by
  constructor
  · rintro ⟨i,m⟩;exact Classical.byContradiction (fun b => a.quiet b i m)
  intro p;exact ⟨_,(a.first p).2⟩

theorem live (j : Nat) (l : j<a.testAt) : ¬target.marked (a.atStep j) := by
  by_cases p : a.hit
  · exact (a.first p).1 j l
  exact a.quiet p j

end Job
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Pace
