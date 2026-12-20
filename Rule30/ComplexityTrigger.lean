import Rule30.ComplexityBoost

/-!
Conditional construction. A Trigger needs only one incoming marker.
It must deliver a bit to the next field and preserve the count.
This is stronger than reporting a bit to an outside observer.
-/
namespace Rule30.Complexity.Sweep
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option Elab.async false

variable {α : Type} {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {i j : Nat}

structure Trigger (n : Nat) where
  ticks : Nat
  width : Nat
  pack : Tape → Tape
  works : ∀ {x s : Tape} {j i : Nat}, 2≤j → i<2*n →
    Running x j i false → drop x j=pack s →
    Running (steps x ticks) (j+width) i (decide (i=0)) ∧
    drop (steps x ticks) (j+width)=s

namespace Trigger

variable (g : Trigger n) (v : α → Bool)

def later := g.ticks+3636*(2*n+2)
def span := g.width+5308*(2*n+2)

def packSlot (a : Slot α n) (s : Tape) := g.pack (Flow.load (input v) (code a) s)
def plan (p : List (Slot α n)) (s : Tape) := p.foldr (g.packSlot v) s

theorem step (a : Slot α n) (hj : 2≤j) (hi : i<2*n)
    (h : Running x j i false) (d : drop x j=g.packSlot v a s) :
    Running (steps x g.later) (j+g.span) (count v a i) false ∧
    drop (steps x g.later) (j+g.span)=s := by
  obtain ⟨u,t⟩ := g.works hj hi h (show _=g.pack _ from d)
  obtain ⟨l,e⟩ := lookup v a i
  have r := Flow.execute (input v) (code a) ⟨i,decide (i=0)⟩ (by omega) u t l
  rw [total,e,←steps_add,Nat.add_assoc] at r
  exact r

theorem run (p : List (Slot α n)) (hj : 2≤j) (hi : i<2*n)
    (h : Running x j i false) (d : drop x j=g.plan v p s) :
    Running (steps x (g.later*p.length)) (j+g.span*p.length) (walk v p i) false ∧
    drop (steps x (g.later*p.length)) (j+g.span*p.length)=s := by
  induction p generalizing x i j with
  | nil => simp [walk];exact ⟨h,d⟩
  | cons a p ih =>
    obtain ⟨u,t⟩ := g.step v a hj hi h (s:=g.plan v p s) d
    have e := ih (by omega) (bound v a i hi) u t
    rw [←steps_add,Nat.add_assoc] at e
    rw [walk,List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ g.later,
      Nat.add_comm _ g.span]
    exact e

def board (p : List (Slot α n)) :=
  Machine.Fixed.supply 0 false (g.plan v p (prefixTape [false] Field.empty))

def time (p : List (Slot α n)) := g.later*p.length+13
def ray (p : List (Slot α n)) := 16+g.span*p.length+10
def site (p : List (Slot α n)) : Int := ↑(g.time p) - ↑(g.ray p)
def seed (p : List (Slot α n)) : Row := RingScan.row (steps (g.board v p) 2)

theorem bit (p : List (Slot α n)) (pos : 0<n) :
    Rule30.run (g.seed v p) (g.time p) (g.site p)=decide (walk v p 0=0) := by
  obtain ⟨u,t⟩ := Machine.Fixed.start 0 false (g.plan v p (prefixTape [false] Field.empty))
  obtain ⟨r,e⟩ := g.run v p (by decide) (by omega) u t
  have m := Flow.terminal (input v) [] ⟨walk v p 0,false⟩ (by omega) r e trivial
  change steps _ (0+15) _=decide (walk v p 0=0) at m
  rw [←steps_add,show g.later*p.length+(0+15)=2+g.time p by unfold time;omega,
    steps_add,←run_eq] at m
  simpa only [atTime,Cascade.frame,Int.zero_add,site,ray,seed,board] using m

end Trigger
end Rule30.Complexity.Sweep
