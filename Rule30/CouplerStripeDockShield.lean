import Rule30.CouplerStripeDockIdle

/-! Through every pre-contact tick the west of the moving
receiver matches the same idle history. The first slot only needs
the two local receiver bits and the target count. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def current (x : Row) (s : Nat) := ray (run x 14) s

theorem actual (x : Row) (s t : Nat) (j : Int) :
    run (current x s) t j=run x (14+s+t) (j+↑s) := by
  rw [current,ray,Stripe.offsetRun,offset,run_add x,run_add x]

theorem port (x : Row) (s m : Nat) (j : Int) :
    current x s (↑(pin m)+j)=ray x (14+s) (source 1 m+j) := by
  rw [current,ray,offset,ray,offset,run_add]
  congr 1
  unfold source writeTime date;omega

structure Ready (x : Row) (r : Bits) (m u : Nat) : Prop where
  load : Near x (Splice.west r 1 m) (source 1 m-1)
  duration : 14≤u
  drives : Splice.Drives x (source 1 m) (drive r) u

variable {x : Row} {r : Bits} {m u N : Nat}

theorem Ready.initial (h : Ready x r m u) :
    Near (run x 14) (seed (arm m false [])) (↑(pin m)-1) := by
  have g : Splice.Drives x (source 1 m) (drive r) (writeTime 1) :=
    fun t l => h.drives t (Nat.lt_of_lt_of_le l h.duration)
  have p := Splice.planned (y:=seed (arm m false [])) h.load g
  rw [show source 1 m+↑(writeTime 1)=↑(pin m) by unfold source;omega] at p
  exact p

theorem Ready.shield (h : Ready x r m u) (s : Nat) (l : 14+s≤u) :
    Near (current x s) (ray (idle r m) s) (↑(pin m)-1) := by
  induction s with
  | zero =>
    rw [current,Stripe.atZero,Stripe.atZero]
    intro i b
    rw [h.initial _ b,idle]
    rw [if_pos (by omega)]
  | succ s ih =>
    have a : (current x s (pin m),current x s (↑(pin m)+1))=
        (ray (idle r m) s (pin m),ray (idle r m) s (↑(pin m)+1)) := by
      have b := port x s m 0
      rw [Int.add_zero,Int.add_zero] at b
      rw [b,port,ports]
      exact h.drives _ (by omega)
    have g : Near (current x s) (ray (idle r m) s) (↑(pin m)+1) := by
      intro j b
      by_cases e : j≤↑(pin m)-1
      · exact ih (by omega) j e
      rcases (show j=↑(pin m) ∨ j=↑(pin m)+1 by omega) with p|p
      · rw [p];exact (Prod.mk.inj a).1
      rw [p];exact (Prod.mk.inj a).2
    intro j b
    rw [current,Stripe.onRay,Stripe.onRay]
    unfold current at g
    rw [g j (by omega),g (j+1) (by omega),g (j+2) (by omega)]

theorem Ready.returns (h : Ready x r m u) (g : Period r m N) (q : Nat)
    (l : turn N q≤u) (j : Int) (a : -1≤j) (b : j<↑(pin m)) :
    current x (shift N q) j=seed (arm m false []) j := by
  rw [h.shield (shift N q) l _ (by omega),g.repeats _ _ a,idle]
  rw [if_pos b]

end Rule30.WriteChain.Dock
