import Rule30.Quad.CarryMask

/-!
The physical copies at the boundary, the four-tick change that
suppresses a report, and the alternative controls guaranteed by a
true carrier. All changes preserve the entire left controller on
arrival at the detector.
-/
namespace Rule30.Quad.Carry
open Compact (processor AtRead alarm)
open Parity.Choice (toggle toggled Pair)
open Motion (Left)
open Center.Cycle (Member mask)
open Center.Masks (full_bit zeroes_bit)
open Fresh (assign)
open Station (Ready)

variable {x : Row} {b : Bool} {n k : Nat}

private theorem both {v w : Nat} (h : Member x 0 n (v &&& w)) :
    Member x 0 n v ∧ Member x 0 n w := by
  rwa [Member,Nat.testBit_and,Bool.and_eq_true] at h

private theorem rail_bit (h : Member x 0 n (rail n k b)) (lt : k<n) : x (1+↑k)=b := by
  have c : (Center.Reverse.word x (0+1) n).testBit k=x (1+↑k) :=
    Center.word_bit x 1 lt
  cases b <;> simp only [Member,rail,Bool.false_eq_true,if_true,if_false,Nat.testBit_xor,
    full_bit,decide_eq_true (Center.Reverse.short _ _ _),
    zeroes_bit lt (Center.Reverse.short _ _ _),c] at h <;> simpa using h

theorem early (h : Ready x processor b) :
    Left (run x 3) 0 (Motion.code (Motion.code output end31) middle) ∧
    Member (run x 3) 0 13 (rail 13 2 b &&& Motion.scan 13 (rail 13 0 (!b)) middle) := by
  have w := h.left
  rw [←Station.fixed] at w
  have z : Left x 0
      (Motion.code (Motion.code (Motion.code output end31) middle) begin3) := w
  exact z.execute (by decide : 0<13) (Motion.restrict h.data (rails b))

theorem cells (h : Ready x processor b) :
    run x 3 3=b ∧ run x 4 1=(!b) := by
  obtain ⟨s,k⟩ := early h
  have g := both k
  have m := s.execute (by decide : 0<13) (w:=rail 13 0 (!b)) g.2
  have c := rail_bit m.2 (by decide)
  rw [←run_add,show 3+middle.length=4 by rfl,show (1:Int)+↑(0:Nat)=1 by decide] at c
  have e := rail_bit g.1 (by decide)
  rw [show (1:Int)+↑(2:Nat)=3 by decide] at e
  exact ⟨e,c⟩

theorem accepts (p : Left x 0 (Motion.code output end31))
    (h : Member x 0 n (accept n b)) (pos : 0<n) :
    AtRead (run x 31) ∧ run x 31 1=b := by
  have z : Left (run x 31) 0 output ∧ Member (run x 31) 0 n (mask n false b) :=
    p.execute pos h
  refine ⟨z.1,?_⟩
  have e := z.2
  have c : (Center.Reverse.word (run x 31) (0+1) n).testBit 0=run x 31 1 := by
    simpa using Center.word_bit (run x 31) (0+1) pos
  cases b <;> simp only [Member,mask,Bool.false_eq_true,if_true,if_false,Nat.testBit_xor,
    full_bit,decide_eq_true (Center.Reverse.short _ _ _),
    zeroes_bit pos (Center.Reverse.short _ _ _),c] at e <;> simpa using e

theorem forced (p : Left x 0 (Motion.code output end31))
    (h : Member x 0 n (force n)) (pos : 0<n) :
    AtRead (run (toggle x 1) 31) ∧ run (toggle x 1) 31 1=false := by
  have z := toggled (k:=0) (a:=accept n false) pos h
  apply accepts _ z pos
  intro i
  rw [toggle,assign,if_neg (by omega),p]

theorem flipped (h : Ready x processor b) (hit : run x 35 1=true) :
    AtRead (run (toggle (run x 4) 1) 31) ∧
    run (toggle (run x 4) 1) 31 1=false := by
  have w := h.left
  rw [←Station.fixed] at w
  have z : Left x 0 (Motion.code (Motion.code output end31) begin4) := w
  have p : Left (run x 4) 0 (Motion.code output end31) ∧
      Member (run x 4) 0 13 (suppress 13) :=
    z.execute (by decide : 0<13) (Motion.restrict h.data (positive b))
  rcases Parity.Choice.either p.2 with u|u
  · have e := (accepts p.1 u (by decide)).2
    rw [←run_add,show 4+31=35 by decide,hit] at e
    exact (Bool.false_ne_true e.symm).elim
  exact forced p.1 u (by decide)

theorem cold (h : Ready x processor true) :
    AtRead (run (toggle (run x 4) 1) 31) ∧
    run (toggle (run x 4) 1) 31 1=false := by
  have w := h.left
  rw [←Station.fixed] at w
  have z : Left x 0 (Motion.code (Motion.code output end31) begin4) := w
  have p : Left (run x 4) 0 (Motion.code output end31) ∧
      Member (run x 4) 0 13 (force 13) :=
    z.execute (by decide : 0<13) (Motion.restrict h.data force_true)
  exact forced p.1 p.2 (by decide)

theorem wide (h : Ready x processor true) : Member x 0 17 widened := by
  have e : Center.Reverse.word x 1 17 % 8192=Center.Reverse.word x 1 13 := by
    rw [show 8192=2^13 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases lt : i<13
    · rw [decide_eq_true lt,Bool.true_and,Center.word_bit _ _ lt,
        Center.word_bit _ _ (by omega)]
    rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [Member,Int.zero_add,widened,Center.Masks.repeat_bit,e,decide_eq_true
    (show Center.Reverse.word x 1 17<8192*2^4 from Center.Reverse.short _ _ _),Bool.true_and]
  exact h.data

def altered (x : Row) := run (toggle (run x 3) 3) 1

private theorem altered_step {s : Motion.Script} {v : Motion.Tape} {a : Nat}
    (p : Left x 0 (Motion.code v s))
    (m : Member x 0 17 (Parity.Choice.perm 17 2 (Motion.scan 17 a s))) :
    Left (run (toggle x 3) s.length) 0 v ∧ Member (run (toggle x 3) s.length) 0 17 a := by
  have u : Left (toggle x 3) 0 (Motion.code v s) := by
    intro j
    rw [toggle,assign,if_neg (by omega)]
    exact p j
  have e := toggled (by decide : 2<17) m
  rw [show (1:Int)+↑(2:Nat)=3 by decide] at e
  exact u.execute (by decide : 0<17) e

theorem hot (h : Ready x processor true) :
    altered x 1=false ∧
    (AtRead (run (altered x) 31) ∧ run (altered x) 31 1=true) ∧
    AtRead (run (toggle (altered x) 1) 31) ∧ run (toggle (altered x) 1) 31 1=false := by
  have w := h.left
  rw [←Station.fixed] at w
  have z : Left x 0 (Motion.code (Motion.code (Motion.code output end31) middle) begin3) := w
  have p : Left (run x 3) 0 (Motion.code (Motion.code output end31) middle) ∧
      Member (run x 3) 0 17 (Parity.Choice.perm 17 2 (Motion.scan 17 (write 17) middle)) :=
    z.execute (by decide : 0<17) (Motion.restrict (wide h) dispatch)
  have d : Left (altered x) 0 (Motion.code output end31) ∧
      Member (altered x) 0 17 (write 17) := altered_step p.1 p.2
  have m := both d.2
  have y := both m.1
  have a := rail_bit y.1 (by decide)
  rw [show (1:Int)+↑(0:Nat)=1 by decide] at a
  exact ⟨a,accepts d.1 y.2 (by decide),forced d.1 m.2 (by decide)⟩

end Rule30.Quad.Carry
