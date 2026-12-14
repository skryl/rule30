import Rule30.Quad.CommandPairAlarm

/-!
The entire fixed program returns every 19312 ticks with a true flag.
Each cycle repeats the four controlled transfers and the detector
test on the continuing register. The operand identities of the first
cycle are stronger than this general invariant.
-/
namespace Rule30.Quad.Command.Pair
open Compact (Last)

variable {x : Row} {V : Program} {b : Bool}

theorem reset (h : Input x V.wire b) (w : Slot V) :
    Input (run x 544) V.rotate.rotate.wire true := by
  have z := (instruction (instruction h).2).2
  rw [←run_add,w.second] at z
  exact z

theorem storage (h : Input x P.wire true) : Input (run x 1088) R.wire true := by
  have z := reset (reset h firstSlot) secondSlot
  rw [←run_add] at z
  exact z

theorem round (h : Input x P.wire true) : Input (run x 19312) P.wire true := by
  have u := restored (storage h)
  rw [←run_add] at u
  exact u

theorem cycles (h : Input x P.wire true) (n : Nat) :
    Input (run x (n*19312)) P.wire true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.succ_mul,run_add]
    exact round ih

def Step (x : Row) (i k : Nat) :=
  Drives x i k ∧
  result x (i+k+1)=(!result x i || data x (i+k+1))

theorem transfer (h : Input x R.wire true) (i k : Nat)
    (z : Drives x i k) (l : (current R (i+k+1)).op=.imply) : Step x i k := by
  refine ⟨z,?_⟩
  rw [(computer h _).1,l,z.1]
  rfl

theorem operations (h : Input x R.wire true) :
    Step x 18 13 ∧ Step x 32 14 ∧ Step x 47 14 ∧ Step x 62 1 := by
  obtain ⟨a,b,c,d⟩ := active h
  exact ⟨transfer h _ _ a (layout ⟨32,by decide⟩),
    transfer h _ _ b (layout ⟨47,by decide⟩),
    transfer h _ _ c (layout ⟨62,by decide⟩),
    transfer h _ _ d (layout ⟨64,by decide⟩)⟩

private theorem watchOp (n : Nat) (lt : n<71) :
    (current P n).op=.erase ↔ n=69 := by
  by_cases e : n<4
  · have a : ∀ i : Fin 4, (current P i.val).op≠.erase := by decide +kernel
    exact iff_of_false (a ⟨n,e⟩) (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤n by omega)
  rw [Nat.add_comm,show j+4=j+1+1+1+1 by omega,Recall.later,Recall.later,
    Recall.later,Recall.later]
  have a : (current R j).op=.erase ↔ j=65 := unique ⟨j,by omega⟩
  exact a.trans (by omega)

theorem monitor (h : Input x P.wire true) (t : Nat) (ht : t<19312) :
    detector.fires (run x t) ↔ t=18768 ∧ run x 18504 1=false := by
  rw [detector,timed h]
  constructor
  · rintro ⟨n,e,w,b⟩
    have z := (watchOp n (by omega)).mp w
    subst n
    exact ⟨e,(computer h 68).2.symm.trans b⟩
  rintro ⟨rfl,b⟩
  exact ⟨69,rfl,(watchOp 69 (by decide)).mpr rfl,(computer h 68).2.trans b⟩

def Cycle (x : Row) :=
  Input x P.wire true ∧ run x 8 1=x 7 ∧ run x 552 1=run x 544 7 ∧
  (let y := run x 1088
   Step y 18 13 ∧ Step y 32 14 ∧ Step y 47 14 ∧ Step y 62 1) ∧
  (∀ t<19312, detector.fires (run x t) ↔ t=18768 ∧ run x 18504 1=false) ∧
  Input (run x 19312) P.wire true

theorem recurring (h : Input x P.wire true) (n : Nat) : Cycle (run x (n*19312)) := by
  have a := cycles h n
  have z := (gate secondSlot (reset a firstSlot)).1
  rw [←run_add] at z
  exact ⟨a,(gate firstSlot a).1,z,operations (storage a),monitor a,round a⟩

theorem indefinite (p q : Bool) (n : Nat) :
    let x := initial p q
    let a := history P (entry p q) (71*n)
    Cycle (run x (n*19312)) ∧ Compact.Suffix (run x (n*19312)) 1 a ∧
    Last a (61+n*19312) := by
  have h : Input (initial p q) P.wire true := prepared _ _ _
  have s : Compact.Suffix (initial p q) 1 (entry p q) := suffix _ _ _
  have l : Last (entry p q) 61 := by
    have b : (entry p q).testBit 61=true ∧ entry p q<2^62 := by cases p <;> cases q <;> decide +kernel
    exact ⟨b.1,fun i hi => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.2
      (Nat.pow_le_pow_right (by decide) (by omega)))⟩
  have z := whole h s (71*n)
  have w := growing h s l (71*n)
  rw [show 71*n*272=n*19312 by omega] at z w
  exact ⟨recurring h n,z,w⟩

end Rule30.Quad.Command.Pair
