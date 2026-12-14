import Rule30.CompassTrain
import Rule30.Pulse

/-!
The same physical train runs on successive states of a changing
register. Every pulse command is a literal raw bit on the right.
Every stage operand and launcher on the left returns before the
next such command is used. The circuits and commands can have
arbitrary finite lengths. Their common exterior is blank.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon.Train.Reload
open Ruler

abbrev taps (k : Nat) := 2*k-1
def margin (p : List Stage) := 2*width p+1
def checkpoint (p : List Stage) (k : Nat) := Rule30.Pulse.time (taps k) (margin p)
def high (p : List Stage) (k N : Nat) := 2*checkpoint p k N
def period (p : List Stage) (k N : Nat) := Rule30.Pulse.delay (high p k N) (margin p)
def visit (p : List Stage) (k N i n : Nat) := period p k N*i+checkpoint p k n

def initial (p : List Stage) (b : Bool) {k : Nat} (c : Fin k → Bool) :=
  Rule30.Pulse.raw (compile p b (fun _ => false)) c

def seed (p : List Stage) (b : Bool) {k : Nat} (c : Fin k → Bool)
    (d : Nat → Bool) (N : Nat) :=
  Rule30.Pulse.code (initial p b c) (taps k) (margin p) d N

def live (b : Bool) {k : Nat} (c : Fin k → Bool) (d : Nat → Bool) (n : Nat) :=
  b ^^ (Rule30.Pulse.enabled c && Rule30.Pulse.parity d (n+1))

variable {p : List Stage} {b : Bool} {k N n : Nat} {c : Fin k → Bool} {d : Nat → Bool}

theorem initial.ok (p : List Stage) (b : Bool) (c : Fin k → Bool) :
    Rule30.Pulse.Input (initial p b c) (taps k) := Rule30.Pulse.raw_input _ _

theorem seed.data (p : List Stage) (b : Bool) (c : Fin k → Bool)
    (d : Nat → Bool) (N : Nat) (j : Int) (le : j≤0) :
    seed p b c d N j=compile p b (fun _ => false) j := by
  rw [seed,Rule30.Pulse.data_site _ _ _ _ _ _ (by omega),
    initial,Rule30.Pulse.raw,if_pos le]

theorem seed.switch (p : List Stage) (b : Bool) (c : Fin k → Bool)
    (d : Nat → Bool) (N : Nat) (i : Fin k) :
    seed p b c d N (2*(i.val:Int)+1)=c i := by
  rw [seed,Rule30.Pulse.data_site _ _ _ _ _ _ (by unfold taps;omega)]
  exact Rule30.Pulse.raw_site _ _ _

theorem seed.command (p : List Stage) (b : Bool) (c : Fin k → Bool)
    (d : Nat → Bool) (h : n<N) :
    seed p b c d N (2*(checkpoint p k n:Int))=d n :=
  Rule30.Pulse.program_site _ _ _ _ h

theorem seed.blank (p : List Stage) (b : Bool) (c : Fin k → Bool)
    (d : Nat → Bool) (N : Nat) :
    Rule30.Pulse.Blank (seed p b c d N) (high p k N) := by
  intro j hj
  have u := Rule30.Pulse.fresh (initial.ok p b c) (margin p) d N
  exact u j (by unfold high checkpoint at hj;omega)

theorem seed.left (p : List Stage) (b : Bool) (c : Fin k → Bool)
    (d : Nat → Bool) (N : Nat) (j : Int) (lt : j< -↑(width p)) :
    seed p b c d N j=false := by
  rw [data _ _ _ _ _ _ (by omega),compile.exterior _ _ _ _ (Or.inl lt)]

theorem seed.again (p : List Stage) (b : Bool) (c : Fin k → Bool)
    (d : Nat → Bool) (N i t : Nat) (j : Int) (lo : -↑(width p)≤j) :
    frame (seed p b c d N) (period p k N*i+t) j=frame (seed p b c d N) t j := by
  induction i with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ i ih =>
    have e := Rule30.Pulse.periodic (blank p b c d N)
      (period p k N*i+t) (margin p) j (by unfold margin;omega)
    change frame (seed p b c d N) (period p k N*i+t+period p k N) j=_ at e
    rw [Nat.mul_succ,show period p k N*i+period p k N+t=period p k N*i+t+period p k N
      by omega,e]
    exact ih

/-- All the raw cells of the train have returned at the same instant
that its input becomes the updated register. -/
theorem ready (p : List Stage) (b : Bool) (c : Fin k → Bool) (d : Nat → Bool)
    (h : n<N) (i : Nat) :
    frame (seed p b c d N) (visit p k N i n) 0=live b c d n ∧
    Loaded (frame (seed p b c d N) (visit p k N i n)) p := by
  constructor
  · rw [visit,seed.again _ _ _ _ _ _ _ _ (by omega),frame,Int.zero_add]
    have e := Rule30.Pulse.controlled (compile p b (fun _ => false)) c (margin p) d h
    simp only [compile.input] at e
    exact e
  intro j lo hi
  rw [visit,seed.again _ _ _ _ _ _ _ _ lo]
  have e := Rule30.Pulse.preserved (initial.ok p b c) (margin p) d h
    j (by unfold margin;omega) hi
  unfold initial at e
  rw [Rule30.Pulse.raw,if_pos (by omega)] at e
  exact e.trans (compile.loaded _ _ _ j lo hi)

theorem runPrefix (u p : List Stage) (b : Bool) (c : Fin k → Bool) (d : Nat → Bool)
    (h : n<N) (i : Nat) :
    let x := frame (seed (u++p) b c d N) (visit (u++p) k N i n)
    view x u p 0=value u (live b c d n) ∧ Loaded (view x u p) p := by
  obtain ⟨v,w⟩ := ready (u++p) b c d h i
  rw [←v]
  exact w.execute

theorem runAll (p : List Stage) (b : Bool) (c : Fin k → Bool) (d : Nat → Bool)
    (h : n<N) (i : Nat) :
    let t := visit p k N i n+cost p
    run (seed p b c d N) t (↑t-↑(width p))=value p (live b c d n) := by
  obtain ⟨v,w⟩ := ready p b c d h i
  have e := w.final
  rw [v] at e
  have a : frame (frame (seed p b c d N) (visit p k N i n)) (cost p) (-↑(width p))=
      value p (live b c d n) := by
    rw [frame,show -↑(width p)+(cost p:Int)=↑(cost p)-↑(width p) by omega,e]
  rw [← add,frame] at a
  dsimp only
  rw [show -↑(width p)+↑(visit p k N i n+cost p:Nat)=
    ↑(visit p k N i n+cost p:Nat)-↑(width p) by omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Ribbon.Train.Reload
