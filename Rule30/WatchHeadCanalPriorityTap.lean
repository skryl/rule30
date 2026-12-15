import Rule30.WatchHeadCanalPriorityCopy

/-! Tap 10 is the first address available for an append. The active
writer can be command zero or command two. Its actual write and its
first later marked read are separated on two of the three branches. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy
open Compass.Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def position (a b : Bool) : Nat := if a then (if b then 39 else 42) else 43

def channel (n : Nat) (a b : Bool) := site n+↑(position a b)

private def topWord (a b : Bool) := fuel (tape a b) >>> (position a b-1)

set_option Elab.async false
set_option maxRecDepth 15000 in
set_option maxHeartbeats 15000000 in
private theorem tested : ∀ a b : Bool,
    Ray.walk (topWord a b) (2*2^10)=topWord a b ^^^ 1 := by decide +kernel

variable (n : Nat) (a b : Bool)

theorem focus : (sender n a b).tap 10=channel n a b := by
  have p : 1≤position a b := by cases a <;> cases b <;> decide
  have q : Fast.Top (board n a b) (site n+1) (fuel (tape a b)) := upper _ _ _
  have e := q.higher (position a b-1)
  rw [show site n+1+↑(position a b-1:Nat)=channel n a b by unfold channel;omega] at e
  exact (sender n a b).locate e 10 (tested _ _)

def assigned (a : Bool) := if a then 3 else 9
def kept (a b : Bool) : Word := if a then [false,b] else []

theorem written (h : a=true ∨ b=true) :
    let c := sender n a b
    c.E+birth a=launch (assigned a) (kept a b++[true]) ∧
    c.E+(birth a-1024)=launch (assigned a) (kept a b++[false]) ∧
    Rightmost (c.row (birth a)) (c.row (birth a-1024)) (channel n a b) := by
  intro c
  have t : 1024≤birth a := by cases a <;> decide
  have e := c.front (birth a-1024) 10
  rw [show c.tap 10=channel n a b from focus _ _ _,
    show birth a-1024+2^10=birth a by omega] at e
  refine ⟨?_,?_,e⟩
  all_goals
    rw [show c.E=launch 0 (tape a b) from rfl]
    cases a <;> cases b <;> first | decide +kernel | exact False.elim (h.elim (by decide) (by decide))

theorem read (h : a=true ∨ b=true) :
    let c := sender n a b
    c.Mark 2 1 (c.row (total a b)) ∧
    Rightmost (c.row (total a b)) (c.row (total a b-1024)) (channel n a b) := by
  intro c
  have t : 1024≤total a b := by
    cases a <;> cases b <;> first | decide | exact False.elim (h.elim (by decide) (by decide))
  have e := c.front (total a b-1024) 10
  rw [show c.tap 10=channel n a b from focus _ _ _,
    show total a b-1024+2^10=total a b by omega] at e
  exact ⟨(commands n a b).2.2.2.2.mpr h,e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy
