import Rule30.TwoSixValveRotorSimulation
import Rule30.Plan.Pinned

/-!
Stationary detector for the restoring loop. The high fields
now lie east of the short control cone. A fixed alternating
left background eventually pins physical site 4 high,
excluding all later occurrences of the word 10111.
-/
namespace Rule30.Two.Six.Valve.Rotor.Fixed
open Plan.Pinned (Alternating)
open Packet (Has evolve)
open Ruler (frame)

def detector : Detector := ⟨3,[true,false,true,true,true],by decide⟩
def stripe (j : Int) := decide (j%2=0)
def Edit (u : Row) (e : Bool) := if e then flip u 8 else u

/-- The counterfactual changes only the first exit wire, at
physical site 8 and tick 6. The ordinary orbit has e=false. -/
def trial (u : Row) (e : Bool) (t : Nat) :=
  if t<6 then run u t else run (Edit (run u 6) e) (t-6)

def control (x y : Bool) := 0x555555+2^24*code x y

structure Front (u : Row) (x y : Bool) : Prop where
  striped : ∀ j : Int, j≤0 → u j=stripe j
  region : Has u (-24) 56 (control x y)

variable {u : Row} {x y : Bool}

theorem actual (u : Row) (t : Nat) : trial u false t=run u t := by
  rw [trial]
  split
  · rfl
  rw [show Edit (run u 6) false=run u 6 by rfl,←run_add,
    Nat.add_sub_of_le (by omega : 6≤t)]

theorem wire (u : Row) (j : Int) : trial u true 6 j≠run u 6 j ↔ j=8 :=
  one (run u 6) 8 j

private theorem persists (h : ∀ j : Int, j≤0 → u j=stripe j) (t : Nat) :
    ∀ j : Int, j≤0 → run u t j=stripe j := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro j l
    rw [run,Rule30.step,ih _ l,ih _ (by omega),localRule]
    by_cases e : j=0
    · subst j;simp [stripe]
    rw [ih _ (by omega)]
    by_cases q : j%2=0
    · simp [stripe,q,show (j-1)%2≠0 by omega]
    simp [stripe,q,show (j-1)%2=0 by omega,show (j+1)%2=0 by omega]

theorem Front.quiet (h : Front u x y) (e : Bool) {t : Nat} (l : 24≤t) :
    ¬detector.fires (trial u e t) := by
  let v := Edit (run u 6) e
  have str (j : Int) (s : j≤0) : v j=stripe j := by
    cases e
    · exact persists h.striped 6 _ s
    change flip (run u 6) 8 j=_
    rw [flip,if_neg (by omega),persists h.striped 6 _ s]
  have a : Alternating v 0 := by
    refine ⟨str _ (by omega),?_⟩
    intro j k
    rw [str _ (by omega),str _ k,Bool.eq_iff_iff]
    simp only [stripe,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  have pin := Plan.Pinned.spread (Plan.Pinned.pin_of_alternating a) 2
  have f : run (run v 18) (t-24) 4=true := pin (t-24)
  rw [←run_add,show 18+(t-24)=t-6 by omega] at f
  intro q
  have g : trial u e t 4=false := q ⟨1,by decide⟩
  rw [trial,if_neg (by omega)] at g
  exact Bool.noConfusion (g.symm.trans f)

end Rule30.Two.Six.Valve.Rotor.Fixed
