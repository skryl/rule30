import Rule30.LampStopQuintRailAlarm

/-!
An arbitrary list of independent counter-balance tests. The Boolean
result from each block is inverted by a generated XOR command, then
controls an extra unit of a fresh physical counter. The script can
finish high exactly when every block has returned to zero.

Every input block must have legal decrements from initial zero.
The required initial first bit is true. No bound on the number of
blocks, the length of a block or the live counter value is imposed.
-/
namespace Rule30.LampStop.Quint.Mixed.Balance
open Grid.Revisit.ClockRail hiding detector fires
open Machine
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter (Dock.date)
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Block := List Cmd
def negate : Op := .gate (Twin.encode (fun b o => b ^^ o)) true
def count (w : Block) := Restart.Op.add false :: w.map Restart.Op.basic
def test (w : Block) : Op := .rail (count w)
def compile : List Block → Script
  | [] => []
  | w::v => negate :: test w :: compile v

def zero (w : Block) := Machine.value 0 w == 0
def balanced (v : List Block) := v.all zero
def Legal (v : List Block) := ∀w∈v, Machine.Safe 0 w

variable {u v : List Block} {w : Block} {b : Bool} {i : Nat}

theorem basic (h : Machine.Safe i w) (r : Nat) (a : Bool) :
    Restart.Valid (w.map Restart.Op.basic) (i+r,a) ∧
    (Restart.finish (w.map Restart.Op.basic) (i+r,a)).1=Machine.value i w+r := by
  induction w generalizing i a with
  | nil => exact ⟨trivial,rfl⟩
  | cons c w ih =>
    rw [Machine.Safe,Machine.legal] at h
    rw [List.map_cons,Restart.Valid,Restart.finish,Restart.Op.eval,Restart.Op.ok,Machine.value]
    have e : Machine.step (i+r) c=Machine.step i c+r := by unfold Machine.step;omega
    rw [e]
    exact ⟨⟨by unfold Machine.legal;omega,(ih h.2 _).1⟩,(ih h.2 _).2⟩

theorem charged (h : Machine.Safe 0 w) (a : Bool) :
    RailPort.Valid (count w) a ∧
    (Restart.finish (count w) (0,a)).1=Machine.value 0 w+a.toNat := by
  have z := basic h a.toNat a
  unfold RailPort.Valid count
  rw [Restart.Valid,Restart.finish,Restart.Op.eval,show (false != a)=a by cases a <;> rfl]
  exact ⟨⟨trivial,z.1⟩,z.2⟩

theorem current (h : Machine.Safe 0 w) (a : Bool) :
    (test w).ok a ∧ (test w).eval a=(!a && zero w) := by
  have z := charged h a
  refine ⟨z.1,?_⟩
  rw [test,Op.eval,RailPort.result,z.2]
  cases a <;> simp [zero,Bool.toNat]

theorem invert (a : Bool) : negate.eval a=(!a) := by
  rw [negate,Op.eval,Twin.all]
  cases a <;> rfl

theorem verified (h : Legal v) (a : Bool) :
    Mixed.Valid (compile v) a ∧ Mixed.eval (compile v) a=(a && balanced v) := by
  induction v generalizing a with
  | nil => simp [compile,Mixed.Valid,Mixed.eval,balanced]
  | cons w v ih =>
    have q := current (h w (by simp)) (!a)
    have z := ih (fun w l => h w (by simp [l])) ((test w).eval (!a))
    rw [compile,Mixed.Valid,Mixed.Valid,Mixed.eval,Mixed.eval,invert]
    refine ⟨⟨trivial,q.1,z.1⟩,?_⟩
    rw [z.2,q.2,Bool.not_not,balanced,balanced,List.all_cons,Bool.and_assoc]

theorem alarm (h : Legal v) (s : Nat) :
    detector.fires (run (row (compile v) true) s) ↔
      s=Dock.date (time (compile v)) ∧ balanced v=true := by
  have z := verified h true
  rw [fires z.1,z.2,Bool.true_and]

theorem pins (h : Legal u) (q : balanced u=true) (w : Block) (v : List Block) :
    let p := compile u
    let s := p ++ negate :: test w :: compile v
    let j := origin (time s) s + delta p
    let x := row s true
    run x (age p+20) (j-13)=false ∧
    run x (age p+76) (j-35)=true := by
  have z := verified h true
  have a := (control z.1 negate (test w::compile v)).2
  rw [z.2,q] at a
  have g : Mixed.Valid (compile u ++ [negate]) true :=
    (valid_append _ _ _).mpr ⟨z.1,trivial,trivial⟩
  have c := (control g (test w) (compile v)).2
  dsimp only
  refine ⟨a,?_⟩
  rw [List.append_assoc,List.singleton_append,age_append,delta_append,eval_append,
    Mixed.eval,Mixed.eval,invert,z.2,q,
    show age [negate]=70 by rfl,show delta [negate]= -28 by rfl,
    show (test w).tap=6 by rfl,show (test w).site=7 by rfl] at c
  rw [show age (compile u)+70+6=age (compile u)+76 by omega,
    show ∀j k : Int,j+(k+ -28)-7=j+k-35 by intro j k;omega] at c
  exact c

theorem suppress (h : Legal u) (l : Machine.Safe 0 w) (g : Legal v) (s : Nat) :
    let p := compile u
    let m := p ++ negate :: test w :: compile v
    let j := origin (time m) m + delta p
    let x := row m true
    (¬detector.fires (run (change (run x (age p)) j negate true) s)) ∧
    (¬detector.fires (run (change (run x (age p+70)) (j-28) (test w) false) s)) := by
  have z := verified h true
  have c := current l true
  have f := verified g ((test w).eval true)
  have a : negate.response (Mixed.eval (compile u) true) true=true := by
    rw [negate,Op.response,Twin.all,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have b : (test w).response (Mixed.eval (compile u++[negate]) true) false=(test w).eval true :=
    rfl
  have e : Mixed.eval (compile v) ((test w).eval true)=false := by rw [f.2,c.2];rfl
  have r := intervention (a:=negate) (d:=true) (v:=test w::compile v) z.1 trivial
    (by rw [a,Mixed.Valid]; exact ⟨c.1,f.1⟩) s
  have p : Mixed.Valid (compile u++[negate]) true :=
    (valid_append _ _ _).mpr ⟨z.1,trivial,trivial⟩
  have t := intervention (a:=test w) (d:=false) (v:=compile v) p
    (charged l true).1 (by rw [b];exact f.1) s
  dsimp only at r t ⊢
  rw [a,Mixed.eval,e] at r
  rw [b,e,List.append_assoc,List.singleton_append,age_append,delta_append,
    show age [negate]=70 by rfl,show delta [negate]= -28 by rfl,
    show ∀j k : Int,j+(k+ -28)=j+k-28 by intro j k;omega] at t
  exact ⟨fun x => Bool.noConfusion (r.mp x).2,fun x => Bool.noConfusion (t.mp x).2⟩

end Rule30.LampStop.Quint.Mixed.Balance
