import Rule30.BobbinLogicReturnProgram

/-! A length obstruction to compiling cyclic control by substituting
the inline prefix expressions. It does not impose these expressions
on other solutions of the three phase equations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem steeringLength (p q : Digit) (w : Tape) : w.length≤(steer p q w).length := by
  induction w generalizing p with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    rw [steer,List.length_cons,List.length_append,List.length_cons]
    have := ih (d+4)
    omega

theorem packetCost (x y : Tape) :
    40*(x.length+y.length)≤(packet x y).length := by
  rw [packet.length]
  have a := steeringLength 1 1 (Exact.key 1 ⟨1,y⟩)
  have b := steeringLength 1 1 x
  have c : y.length≤(Exact.key 1 ⟨1,y⟩).length := by
    rw [Exact.key,middle,List.length_map]
    exact steeringLength 1 1 y
  change 40*(x.length+y.length) ≤
    40*((steer 1 1 (Exact.key 1 ⟨1,y⟩)).length+(steer 1 1 x).length)
  omega

theorem guardLength (j : Nat) : 0<(Drift.guard j 2).length := by
  have a := Drift.guard_ok j 2
  apply List.length_pos_iff.mpr
  intro e
  rw [Drift.Wait,e] at a
  have b := Drift.Sends.empty (Drift.flat (2*j))
  exact absurd (a.2.symm.trans b.2) (by decide)

theorem encodeLength (n : Nat) (p : Digit) (w : Tape) :
    w.length≤(Drift.encode n p w).length := by
  induction w generalizing p with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    rw [Drift.encode,Drift.token,List.length_cons,List.length_append,List.length_append,
      List.length_cons,List.length_nil]
    have := ih (d+3)
    omega

theorem singleLength (w : Tape) : w.length≤(Drift.single w).length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    rw [Drift.single,List.flatMap_cons,←Drift.single,Drift.emit,List.length_cons,
      List.length_append,List.length_append,List.length_append,List.length_cons,List.length_nil]
    omega

theorem convertCost (s t w : Tape) (h : 2≤s.length) :
    w.length<(Drift.convert s t w).length := by
  rw [Drift.convert,List.length_append,List.length_append]
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,Nat.add_comm 2,Drift.deposit,Drift.delay,Drift.frame,
    List.length_append,List.length_append]
  have a := guardLength (m/2)
  split
  · have b := encodeLength (2*(m/2)) 4 w
    omega
  have c := encodeLength (2*(m/2)) 4 (Drift.single w)
  have d := singleLength w
  omega

theorem edgeCost (s t : Path) (l r a c : Tape) (h : 2≤s.before.length)
    (e : ∀b,2≤(s.after b).length) :
    40*(a.length+c.length+2)<(edge s t l r a c).length := by
  apply Nat.lt_of_le_of_lt _ (convertCost _ _ _ h)
  rw [List.length_append,List.length_append]
  have f := convertCost (s.after false) (t.after false) a (e _)
  have g := convertCost (s.after true) (t.after true) c (e _)
  have j := packetCost (Drift.convert (s.after false) (t.after false) a)
    (Drift.convert (s.after true) (t.after true) c)
  omega

theorem readLeftCost (a c : Banks) :
    40*(a.front.length+c.front.length+2)<(readLeft a c).front.length :=
  edgeCost caller _ _ _ _ _ (by decide) (by decide)

theorem readRightCost (a c : Banks) :
    40*(a.front.length+c.front.length+2)<(readRight a c).front.length :=
  edgeCost caller _ _ _ _ _ (by decide) (by decide)

variable {Q : Type}

theorem falls (p : Q → Two.Instr Q) (f : Store Q) (s : Two.Config Q) :
    (f (Two.step p s).pc).front.length < (insert p f s.pc).front.length := by
  unfold Two.step insert
  cases p s.pc with
  | incX r => exact convertCost still grow _ (by decide)
  | incY r => exact convertCost still still _ (by decide)
  | halt => exact convertCost still still _ (by decide)
  | decX n z =>
    have h := readLeftCost (f z) (f n)
    dsimp only
    split <;> dsimp only <;> omega
  | decY n z =>
    have h := readRightCost (f z) (f n)
    dsimp only
    split <;> dsimp only <;> omega

/-- Any path of exact inline substitutions consumes at least one unit
of the original front word per instruction. Halt labels are exempt. -/
theorem noInlineCycle (p : Q → Two.Instr Q) (f : Store Q)
    (h : ∀q,p q≠.halt → (f q).front=(insert p f q).front)
    (s : Two.Config Q) : Halts (Two.step p) (Two.stopped p) s := by
  suffices ∀k, (f s.pc).front.length≤k → Halts (Two.step p) (Two.stopped p) s from
    this _ (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    intro e
    by_cases g : p s.pc=.halt
    · exact ⟨0,g⟩
    have m := falls p f s
    rw [←h s.pc g] at m
    obtain ⟨i,v⟩ := ih _ (Nat.lt_of_lt_of_le m e) (Two.step p s) (Nat.le_refl _)
    exact ⟨i+1,v⟩

theorem budgetCost (p : Q → Two.Instr Q) (q : Q) (k : Nat) :
    k≤(program p k q).front.length := by
  induction k generalizing q with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let s : Two.Config Q := ⟨q,0,0⟩
    exact Nat.lt_of_le_of_lt (ih _) (falls p (program p k) s)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
