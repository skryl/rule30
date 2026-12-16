import Rule30.QueueVetoGeneratedDetector

/-! An alternative sender when the moving tap has a very long run of
zeros immediately above it. Both the quiet copy and a one-cell
contact veto reach a permanent lock. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable {x : Row} {z : Nat}
def fits (x : Row) (z : Nat) := ∀i≤(108:Int), x i=lay 0 4 z i

private theorem copied (h : fits x z) (n : Nat) (i : Int) (e : i+↑n≤108) :
    run x n i=run (lay 0 4 z) n i :=
  light_cone (fun j _ l => h _ (by omega))

private theorem preserve {m : Nat} (h : fits x z) (l : m≤94)
    (g : trace (lay 0 4 z) 0 4 m) : trace x 0 4 m := by
  constructor
  · intro j hj
    obtain ⟨u,v⟩ := g.1 j hj
    constructor
    · exact fun i => (copied h j _ (by omega)).trans (u i)
    rwa [hit,copied h j _ (by omega),copied h j _ (by omega)]
  exact fun i => (copied h _ _ (by omega)).trans (g.2 i)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3300000 in
theorem fire (h : fits x 0x08e86cc7) :
    trace x 0 4 72 ∧ Queue.Tower.Sentry.Canal.Pulse (run x 72) 0 := by
  obtain ⟨a,c⟩ := signal (k:=72) (t:=4) (z:=0x08e86cc7) (by decide +kernel) 0
  have r := preserve h (by decide) a
  refine ⟨r,r.2.phase (by decide),?_⟩
  intro i l
  rw [copied h _ _ (by omega)]
  exact c.2 _ l

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4300000 in
theorem block (h : fits x z) (e : z=0x78e86cc7 ∨ z=0x48e86cc7) : Off x 0 := by
  have check : inspect sleeps 94 4 z=true := by rcases e with rfl|rfl <;> decide +kernel
  obtain ⟨a,y,g,r⟩ := inspected check 0
  have u := preserve h (by decide) a
  apply u.off
  apply Locked.forever (t:=4+94)
  rw [sleeps,decide_eq_true_eq] at g
  refine ⟨u.2,y%2^11,g,?_⟩
  intro i l
  rw [copied h _ _ (by omega),r,Queue.Tower.Sentry.Canal.upper,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

end Rule30.Copper.Loop
