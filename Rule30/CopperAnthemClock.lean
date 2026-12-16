import Rule30.CopperAnthemTime

/-! One stationary column suffices. A sample at site zero differing from its predecessor thirteen ticks earlier is equivalent to recurrence on these inputs. -/
namespace Rule30.Copper.Anthem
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
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

open Repetition (Failed Broken)

private theorem test (q : Socket) (u : Word) :
    Failed (run (Chant.board q u)) 0 ↔ run (Chant.board q u) q.tick (Chant.port q)=true := by
  have p := Chant.panel q u
  rw [Chant.board,Copper.centered,Chant.base,Copper.inTime p (Copper.clean p.1 (Chant.reserved q)),
    Chant.trigger]
  exact (show ∀b : Bool,(!b)=false ↔ b=true by decide) _

private theorem broken (q : Socket) (u : Word)
    (e : run (Chant.board q u) q.tick (Chant.port q)=true) :
    Broken (run (Chant.board q u)) 0 (Chant.due q+1) := by
  have p := Chant.panel q u
  have v := Chant.trigger q u
  rw [e] at v
  have f := (Copper.announce p (Copper.clean p.1 (Chant.reserved q)) v).2
  simpa only [Broken,Chant.board,Copper.translate,Int.add_zero,Chant.base,Chant.due] using f

variable (h n : Nat) (x y : Bool)
theorem firstMiss (e : nand x y=true) :
    Broken (run (row h n x y)) 0 (Chant.due (rig h n)+1) :=
  broken (rig h n) _ ((contact h n x y).trans e)

theorem heartbeat : Failed (run (row h n x y)) 0 ↔ nand x y=true := by
  rw [row,Quartet.mounted,test]
  exact iff_of_eq (congrArg (fun b => b=true) (contact h n x y))

theorem unbroken (e : nand x y=false) (t : Nat) :
    run (row h n x y) (t+13) 0=run (row h n x y) t 0 := by
  apply Classical.byContradiction
  intro a
  exact Bool.false_ne_true (e.symm.trans ((heartbeat h n x y).mp ⟨t,a⟩))

theorem detects : Failed (run ((code h n).row (tape h x y))) 0 ↔
    ∃j,∀i,Triple (root h x y) (j+i) ↔ i%40=0 := by
  rw [installed,heartbeat,recurring]

end Rule30.Copper.Anthem
