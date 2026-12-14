import Rule30.Quad.Adapter

/-!
A 35-tick exposure step for the right-moving carrier. Both incoming
values can interact with fresh data. The read is an ordinary physical
cell at the interface between the controller and the evolving suffix.
-/
namespace Rule30.Quad.Probe
open Center Center.Cycle Center.Masks Center.Reverse
open Motion (Left words scan restrict)
open ReturnMemory (Out outgoing)

def pattern : Nat := 0x7e017fff5
def expose := words 35 pattern 0x1f000000

set_option maxRecDepth 85000 in
set_option maxHeartbeats 40000000 in
theorem admissible (b : Bool) :
    outgoing b &&& scan 13 (full 13) expose = outgoing b :=
  by decide +revert +kernel

variable {x : Row} {j : Int} {n s : Nat} {v : Motion.Tape} {qs : Motion.Script} {b : Bool}

theorem trace (h : Left x j (Motion.code v qs)) (pos : 0<n)
    (m : Member x j n (scan n s qs)) :
    ∀ i : Nat, ∀ hi : i<qs.length, run x i j = qs[i].1 := by
  induction qs generalizing x with
  | nil => simp
  | cons q qs ih =>
    rw [scan,Member,Nat.testBit_and,Bool.and_eq_true] at m
    have e : x j=q.1 := h.head
    rw [←e] at m
    have p := h.next (fun lo => mask_ok pos lo m.1)
    intro i hi
    cases i with
    | zero => exact e
    | succ i =>
      rw [List.getElem_cons_succ,Nat.add_comm,run_add]
      exact ih p (pre_step _ _ _ _ m.2) i (by simpa using hi)

theorem ready (h : Left x j (Motion.code v expose)) (d : Out x j b) :
    Left (run x 35) j v ∧ ∀ i<35, run x i j = pattern.testBit i := by
  have m := restrict d (admissible b)
  refine ⟨(h.execute (by decide : 0<13) m).1,?_⟩
  intro i hi
  have z := trace h (by decide : 0<13) m i hi
  simpa only [expose,words,List.getElem_ofFn] using z

def compute (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => driven (compute a k) (pattern.testBit k)

def test (a : Nat) := (compute a 35).testBit 0
def event (x : Row) (j : Int) := test (word x (j+1) 36)

theorem read (h : Left x j (Motion.code v expose)) (d : Out x j b) :
    run x 35 (j+1) = event x j := by
  have pulse (k i : Nat) (hi : k+i<36) :
      (compute (word x (j+1) 36) k).testBit i = run x k (j+1+i) := by
    induction k generalizing i with
    | zero => exact word_bit _ _ (by omega)
    | succ k ih =>
      rw [compute,driven_bit,ih i (by omega),ih (i+1) (by omega),run,step,
        show j+1+↑(i+1)=j+1+↑i+1 by omega]
      by_cases e : i=0
      · subst i
        simp [(ready h d).2 k (by omega)]
      rw [if_neg e,ih (i-1) (by omega),show j+1+↑(i-1)=j+1+↑i-1 by omega]
  simpa [event,test] using (pulse 35 0 (by decide)).symm

end Rule30.Quad.Probe
