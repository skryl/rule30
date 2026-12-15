import Rule30.CompassBellCrestSplitExec

/-!
The delay is the number of source commands to a comparison
position in the final pass. It applies without deciding the
outcome of that comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)

def expand : Nat → Word → Word
  | 0,u => u
  | h+1,u => expand h (grow u)

theorem expanded (h : Nat) (v : Word) : (expand h v).length=2^h*v.length := by
  induction h generalizing v with
  | zero => simp [expand]
  | succ h ih =>
    rw [expand,ih,growth,Nat.pow_succ,Nat.mul_assoc]

theorem reaches (h : Nat) (u v : Word) :
    Trip (tape h u v) (date h u v-15) (tape 0 (walk h u) (expand h v)) := by
  induction h generalizing u v with
  | zero => exact ⟨rfl,fun _ l => by rw [date] at l;omega⟩
  | succ h ih =>
    have q := (budget h (half false u) (grow v) (Nat.le_refl _)).1
    rw [date,show ∀ k,k+date h (half false u) (grow v)-15=
      k+(date h (half false u) (grow v)-15) from fun _ => by omega,walk,expand]
    exact (trip (moves _ _ _)).join (ih _ _)

structure Input where
  h : Nat
  m : Nat
  n : Nat
  left : m<2^h
  right : n≤2^h

namespace Input
variable (a : Input)
def data := Rise.pair a.m a.n
def seed := tape a.h a.data [true]
def checkAt := date a.h a.data [true]
abbrev hit := a.m<a.n
def atStep := state a.seed
def fuel (h : Nat) := cap h (2*2^h) 1

theorem bounded : 15≤a.checkAt ∧ a.checkAt≤fuel a.h := by
  have e := a.left
  have g := a.right
  exact budget _ _ _ (by rw [data,Rise.sizePair];omega)

theorem arrived :
    Trip a.seed (a.checkAt-15) (tape 0 (if a.hit then [false] else []) (expand a.h [true])) := by
  have z := reaches a.h a.data [true]
  rw [data,projected _ _ _ a.left a.right] at z
  exact z

theorem first (h : a.hit) : First a.seed a.checkAt := by
  have g := a.arrived
  rw [if_pos h] at g
  have z := g.arrive (terminal _)
  rwa [Nat.sub_add_cancel a.bounded.1] at z

theorem quiet (h : ¬a.hit) : Silent a.seed := by
  have g := a.arrived
  rw [if_neg h] at g
  apply g.silent
  apply (trip (finalStep _)).silent
  exact endless _ (by rw [growth,expanded];have := Nat.two_pow_pos a.h;simp;omega)

theorem verdict : Halts CTS.next target.marked (initial a.seed) ↔ a.hit := by
  constructor
  · rintro ⟨i,m⟩;exact Classical.byContradiction (fun b => a.quiet b i m)
  intro h;exact ⟨_,(a.first h).2⟩

theorem live (j : Nat) (l : j<a.checkAt) : ¬target.marked (a.atStep j) := by
  by_cases h : a.hit
  · exact (a.first h).1 j l
  exact a.quiet h j

end Input

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
