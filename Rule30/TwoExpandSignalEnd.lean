import Rule30.TwoExpandSignalPulse

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

def finish := (cmd .hold).load ((cmd .hold).load destination)

private def root := 0x6ff1c4c48348a8b214de45eefbfe79178617f8ef3a23682628f6615

private def destCheck : Check :=
  fun w z => decide (w≤220) && (z%2^w==root%2^w)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem initial : ∀ i : Fin 220, root.testBit i.val=destination i.val := by
  decide +kernel

private theorem dest_ok : Sound destCheck destination := by
  intro w z h i l
  simp only [destCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have e := congrArg (fun u : Nat => u.testBit i) h.2
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at e
  exact e.trans (initial ⟨i,by omega⟩)

private def penultimate :=
  0x5ba3f1103a9fe9bd943f3b004100acb75eb09127210d5eef670d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217

private def finalWord :=
  0x9a304ebd8d14335672d741f01cb81f7f7ee349cff0edef34a7c0d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217

private def clean (c : Check) (z : Nat) :=
  c 384 z=true ∧ tests z 0=false ∧ dark (cycle z) 1 (179-1)=true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem confirmed :
    clean (command .hold (command .hold destCheck)) penultimate ∧
    clean (command .hold destCheck) finalWord := by
  unfold clean
  decide +kernel

private theorem resting {c : Check} {t : Nat} (q : Live x 0 b y)
    (p : Sound c y) (h : clean c z) (lt : t<179) : ¬alarm.fires (run x t) := by
  have a (i : Nat) (f : i<384) : x (-↑i)=z.testBit i := by
    rw [p _ _ h.1 i f,←q.left i,Int.zero_sub]
  rw [only_start a h.2.2 (by decide) lt,h.2.1]
  simp

private theorem shut (q : Live x 0 b destination) (t : Nat) : ¬alarm.fires (run x t) := by
  intro h
  have e : ∀ j : Fin 17, ¬∀ i : Fin 16, Latched.col i.val j.val=marker.testBit i.val := by
    decide +kernel
  apply e ⟨t%17,by omega⟩
  intro i
  have a := (alarm_iff.mp h).1 i.val (by omega)
  rw [((q.data.landed q.left).run t).1] at a
  simpa [Latched.col,Latched.read] using a

theorem finished (q : Live x 0 b finish) (t : Nat) : ¬alarm.fires (run x t) := by
  by_cases p : t<179
  · exact resting q (command_ok (command_ok dest_ok .hold) .hold) confirmed.1 p
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  rw [run_add]
  have v : Live (run x 179) 0 b ((cmd .hold).load destination) := by
    have a := Live.next (c:=cmd .hold) (y:=(cmd .hold).load destination) q
    cases b <;> exact a
  by_cases d : i<179
  · exact resting v (command_ok dest_ok .hold) confirmed.2 d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  rw [run_add]
  exact shut v.next j

end Rule30.Two.Expand.Signal
