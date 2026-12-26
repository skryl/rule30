import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveLoopProgram

/-! Execute any four chosen orders cyclically on a fixed
pair of right-moving rays. The data can vary independently, and
both physical outputs immediately enter another western gate. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Loop
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] cell

def setup (y : Row) (o : Int) (p : Program) (f g : Bool) :=
  install y o (frame p 0 f g)

def registers (p : Program) (f g : Bool) : Nat → Bool × Bool
  | 0 => (f,g)
  | m+1 =>
    let d := registers p f g m
    (p (phase m)).act d.1 d.2

theorem width (h : Page) (i : Lane) : slot i (head h 0)<2^31 := by
  decide +revert +kernel

theorem finite (y : Row) (o : Int) (p : Program) (f g : Bool) :
    let x := setup y o p f g
    (∀j : Int,j<o → x j=y j) ∧ (∀j : Int,o+30<j → x j=false) := by
  have z : frame p 0 f g<2^31 :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow (width _ _) (by cases f <;> decide))
      (by cases g <;> decide)
  constructor
  · intro i l
    exact if_pos l
  intro i l
  dsimp only [setup,install]
  rw [if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z
    (Nat.pow_le_pow_right (by decide) (by omega)))

variable {x : Row} {o : Int} {p : Program} {f g : Bool}

theorem run (h : Suffix x 0 o (frame p 0 f g)) (m : Nat) :
    let d := registers p f g m
    Suffix x (16*m) o (frame p m d.1 d.2) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have v := Suffix.after ih 16
    rw [transfer,←Nat.mul_succ] at v
    exact v

theorem data (h : Suffix x 0 o (frame p 0 f g)) (m : Nat) :
    let d := registers p f g m
    cell x (16*m) (o+1)=d.1 ∧ cell x (16*m) o=d.2 := by
  have a := run h m
  have b := a 0
  rw [Int.natCast_zero,Int.add_zero] at b
  exact ⟨(a 1).trans (pins _ _ _ _ _).1,b.trans (pins _ _ _ _ _).2⟩

/-- The program on all higher rays returns to exactly its
initial state every four orders, irrespective of operand edits. -/
theorem returns (h : Suffix x 0 o (frame p 0 f g)) (m i : Nat) (l : 2≤i) :
    cell x (64*m) (o+↑i)=cell x 0 (o+↑i) := by
  have u (a b : Bool) : (2*a.toNat).testBit i=false ∧ b.toNat.testBit i=false := by
    have e : 2^2≤2^i := Nat.pow_le_pow_right (by decide) l
    exact ⟨Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases a <;> decide) e),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases b <;> decide) e)⟩
  rw [show 64*m=16*(4*m) by omega,run h (4*m) i,h i]
  simp only [frame,seed,head,Nat.mul_mod_right,Nat.testBit_or,(u _ false).1,
    (u false _).2,Bool.or_false]

structure Execution (x : Row) (o : Int) (p : Program) (f g : Bool) : Prop where
  initial : Suffix x 0 o (frame p 0 f g)
  result : ∀m,let d := registers p f g m
    cell x (16*m) (o+1)=d.1 ∧ cell x (16*m) o=d.2
  recurring : ∀m i : Nat,2≤i → cell x (64*m) (o+↑i)=cell x 0 (o+↑i)
  write : ∀m,let t := 16*m
    let u := (p (phase m)).act (cell x t (o+1)) (cell x t o)
    cell x (t+16) (o+1)=u.1 ∧ cell x (t+16) o=u.2 ∧
    cell x (t+16+1) (o-1)=(cell x (t+16) (o-1) ^^ (u.2 || u.1))

theorem execute (h : Suffix x 0 o (frame p 0 f g)) : Execution x o p f g := by
  refine ⟨h,data h,returns h,?_⟩
  intro m
  have z := data h (m+1)
  simp only [Nat.mul_succ,registers] at z
  dsimp only
  rw [(data h m).1,(data h m).2,update x (16*m+16) (o-1),Int.sub_add_cancel,show o-1+2=o+1 by omega,
    z.1,z.2]
  exact ⟨rfl,rfl,rfl⟩

theorem forever (y : Row) (o : Int) (p : Program) (f g : Bool) :
    Execution (setup y o p f g) o p f g :=
  execute (load y o _)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Loop
