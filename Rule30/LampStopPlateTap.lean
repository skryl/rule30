import Rule30.LampStopPlatePins

/-!
Every letter occupies two candidate slots. The appropriate raw mark
is high in just one of them if the letter is present. On a comparison
copy, changing one fresh mark reverses the result in its own slot
exactly when that slot is selected by the thinning pass.
-/
namespace Rule30.LampStop.Plate
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live)
set_option Elab.async false
set_option maxHeartbeats 680000
set_option exponentiation.threshold 420

def edit (x : Row) (j : Int) (toggle : Bool) :=
  if toggle then Shuttle.Switch.flip (run x 9) (j+292) else run x 9
def last (x : Row) (j : Int) (i b change : Bool) :=
  window (run (edit x j change) (elapsed i)) (j+9+↑(elapsed i)) (target i) b
def read (x : Row) (m : Nat) (i b thin : Bool) :=
  let j := origin m-326
  if thin then last x j i b false else window (run x 9) (j+9) 283 b
def valid (s : Fin 3) (i thin : Bool) := !(thin && high i s)

variable {x : Row} {j : Int} {a : Bool} {s : Fin 3} {u : Commands}

theorem toggle {v : Nat} (h : Has x j 328 v) : Has (Shuttle.Switch.flip x (j+283)) j 328 (v ^^^ 2^283) := by
  intro k l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h k l,Shuttle.Switch.flip]
  by_cases t : k=283
  · subst k;simp
  rw [decide_eq_false (by omega),Bool.xor_false,if_neg (by omega)]

theorem changed (h : Has x j 342 (initial a s)) (c : Bool) :
    Has (edit x j c) (j+9) 328 (trial a s c) := by
  cases c <;> simp only [trial,edit,Bool.false_eq_true,↓reduceIte]
  · exact prepared h
  have q := toggle (prepared h)
  rw [show j+9+283=j+292 by omega] at q
  exact q

theorem finish (h : Has x j 342 (initial a s)) (c i : Bool) :
    Has (run (edit x j c) (elapsed i)) (j+9+↑(elapsed i)) (room i-4) (output a s c i) := by
  have q := (changed h c).checked (middleCheck a s c i)
  rw [Sail.sizes] at q
  have e := q.after (m:=room i-4) 2 (by cases i <;> decide)
  rw [←run_add,Int.add_assoc (j+9),←Int.natCast_add] at e
  exact e

theorem causal (h : Has x j 342 (initial a s)) (c i b : Bool) :
    last x j i b c=if (a ^^ c) && !high i s then Weave.letter b else [] := by
  exact project (finish h c i) (outputCheck a s c i) (by cases i <;> decide)
    (by cases i <;> decide) b

theorem present (h : Live x s (enable a::u)) :
    Has x (origin (u.length+1)-326) 342 (initial a s) := by
  obtain ⟨y,q,d⟩ := h.copy
  have b : Has x (origin (u.length+1)-326) 326 (trit.command (enable a)) := by
    intro i l
    rw [q _ (by rw [List.length_cons];unfold origin;omega),
      show origin (u.length+1)-326=trit.start (origin (u.length+1)) 0 by
        change _=origin (u.length+1)-326*(0+1);omega]
    exact d.tape 0 i l
  exact b.append (b:=trit.state s) (m:=16) (by
    rw [show origin (u.length+1)-326+↑(326:Nat)=origin (u.length+1) by omega]
    exact h.reg)

theorem report (h : Live x s (enable a::u)) (i b thin : Bool) :
    read x (u.length+1) i b thin=if a && valid s i thin then Weave.letter b else [] := by
  have d := present h
  cases thin
  · have r := project (prepared d) (inputCheck a s).2 (by decide) (by decide) b
    simpa only [read,valid,Bool.false_eq_true,↓reduceIte,Bool.false_and,Bool.not_false,
      Bool.and_true] using r
  simp only [read,↓reduceIte,causal d,valid,Bool.true_and,Bool.xor_false]

theorem effect (h : Live x s (enable a::u)) (i b : Bool) :
    let j := origin (u.length+1)-326
    (∀ r : Fin 3,run x (6+r.val) (j+292)=false) ∧
    run x 9 (j+292)=a ∧
    (last x j i b true≠last x j i b false ↔ high i s=false) := by
  have d := present h
  refine ⟨(fresh d).1,(fresh d).2,?_⟩
  rw [causal d,causal d]
  cases a <;> cases b <;> cases high i s <;> decide

end Rule30.LampStop.Plate
