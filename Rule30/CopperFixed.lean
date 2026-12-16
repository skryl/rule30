import Rule30.CopperIndexed
import Rule30.CompassQueueEncoding

/-! Normalize the clock to column zero. All scheduled trials
have exactly the same Canal half-line on and west of the receiver
and a blank right exterior. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Repetition
open CTS (Program)
open Pulse (Word)

def place (x : Row) (d : Int) : Row := fun i => x (d+i)

theorem translate (x : Row) (d : Int) (t : Nat) (i : Int) :
    run (place x d) t i=run x t (d+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show d+(i-1)=d+i-1 by omega,Int.add_assoc]

theorem centered (x : Row) (d : Int) :
    Failed (run (place x d)) 0 ↔ Failed (run x) d := by
  unfold Failed
  simp only [translate,Int.add_zero]

variable (p : Program) (j : Nat) (b : Bool) (u v : Word) (a : Nat)

def fixed (T : Nat) :=
  place ((device p j b u).deck 0 v) (sensor p j T (T+1))

theorem tail (i : Int) (h : Queue.stop p<i) :
    (device p j b u).deck 0 v i=false := by
  let s := device p j b u
  have z := (Queue.panel p).geometry (j+1)
  have d : (Queue.panel p).source= -2 := rfl
  have e : s.q.tap s.k≤i := by
    change (Queue.panel p).tap (j+1)≤i
    unfold Queue.stop at h
    omega
  rw [Queue.Splice.deck,(device p j b u).preserved _ _ e]
  change (Queue.panel p).stream (0+Queue.launch 0 v) i=false
  rw [Nat.zero_add]
  exact Queue.outside p v i (.inr h)

theorem footprint (h : Queue.launch 0 v+a=Queue.launch j (b::u)) :
    let T := lead p j a
    let x := fixed p j b u v T
    Lower x 0 5 ∧
      (∀ i, Queue.stop p-sensor p j T (T+1)<i → x i=false) ∧
      (Failed (run x) 0 ↔ b=true) := by
  obtain ⟨_,g,c⟩ := appointment p j b u v a h
  let T := lead p j a
  let r := (Queue.panel p).tap (j+1)
  have l := (rewound g.1).west
  rw [show port r T-41*↑T-41=sensor p j T (T+1) by unfold sensor r;omega] at l
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [fixed,place,show sensor p j T (T+1)+(0-↑i)=sensor p j T (T+1)-↑i by omega]
    exact l i
  · intro i e
    exact tail p j b u v _ (by omega)
  exact (centered _ _).trans ((inTime g (clean g.1 (Nat.lt_succ_self T))).trans
    (by rw [c];simp))

end Rule30.Copper
