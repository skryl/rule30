import Rule30.PentaSpliceSignalBench

/-! Read two live heads, the operand, the generated command,
a second copy of that command and the absorbing empty bit.
All of them are on the same ordinary orbit as the detector. -/
namespace Rule30.Penta.Splice.Signal
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Chime (Source)
open Bell (focus translate)
set_option Elab.async false
variable {x y : Row} {u : Source} {i : Nat} {d b : Bool} {s : Option Bool}

theorem operand (h : Ready x b s y) : x (-1)=b := by
  have k := Dense.shielded (q:=Five.code b)
    ((show ∀z : Bool,Dense.safe (Five.code z)=true by decide +kernel) b)
  have v : Packet.Has x (-19) 19 (Five.code b) := (Routing.Op.readied k h.base).1
  exact (v 18 (by decide)).symm.trans (by cases b <;> decide)

theorem flag (u : Source) (d : Bool) (i : Nat) (l : i≤2*u.r) :
    run (row u d) (195*i) (spot u i+3)=true ↔ CTS.halted (u.atStep d (2*i)) := by
  have r := latch (reached u d i l)
  rw [focus,Int.add_comm] at r
  rw [r,←hit]
  cases live u d i <;> simp

theorem repeatFlag (u : Source) (d : Bool) (i : Nat) (l : i<2*u.r) :
    run (row u d) (195*i+65) (spot u i-20)=true ↔ CTS.halted (u.atStep d (2*i)) := by
  have r := marked (delivered (prepared (reached u d i (Nat.le_of_lt l)) l))
  rw [turn,translate,←run_add,show (7:Int)-27+spot u i=spot u i-20 by omega] at r
  rw [r,←hit]
  cases live u d i <;> simp [tag]

theorem heads (h : u.Clear d i) (l : i≤2*u.r) :
    (u.atStep d (2*i)).tape.head?=some (run (row u d) (195*i) (spot u i+7)) ∧
    (u.atStep d (2*i+1)).tape.head?=some (run (row u d) (195*i+1) (spot u i+6)) := by
  have r := reached u d i l
  rw [Bench,clear h,before] at r
  obtain ⟨q,g⟩ := Bell.Tag.complement r
  rw [←run_add] at g
  rw [q,g,Chime.Source.nextAt,u.reached d i h]
  exact u.head d i

theorem trace (h : u.Clear d i) (l : i<2*u.r) :
    let x := row u d
    let a := spot u i
    let t := 195*i
    run x t (a-1)=bit u i ∧ run x t (a+7)=u.tape.stateAt d i ∧
    run x (t+13) (a-4)=(bit u i || u.tape.stateAt d i) ∧
    run x (t+65) (a-22)=run x (t+13) (a-4) ∧
    (run x (t+195) (a-84)=true ↔ u.test (mode u i,run x (t+13) (a-4))=true) := by
  have r := reached u d i (Nat.le_of_lt l)
  rw [clear h] at r
  have q := prepared r l
  have p := operand q
  have f := pulse q
  rw [focus,show (-1:Int)+spot u i=spot u i-1 by omega] at p
  rw [translate,←run_add,translate,←run_add,
    show (-4:Int)+spot u i=spot u i-4 by omega,show (-22:Int)+spot u i=spot u i-22 by omega] at f
  have a := flag u d (i+1) l
  rw [←hit,live,clear h,Nat.mul_succ,show spot u (i+1)+3=spot u i-84 by unfold spot;omega] at a
  have g := Bell.Tag.complement (x:=run (row u d) (195*i)) (i:=spot u i)
    (d:=u.tape.stateAt d i) (y:=store u i) r
  dsimp only
  refine ⟨p,g.1,f.1,f.2.1.trans f.1.symm,?_⟩
  rw [a,f.1]
  change update u i (some (bit u i || u.tape.stateAt d i))=none ↔ _
  rw [update]
  split <;> simp_all only [not_true_eq_false,reduceCtorEq,iff_self]

end Rule30.Penta.Splice.Signal
