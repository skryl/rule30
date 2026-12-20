import Rule30.BobbinRelayRailTwinStageFive

/-!
Each instruction consumes its current register, exposes the exact
continuation, and writes a complete new register on ordinary ticks.
The adjacent branch operand is a physical cell of the current row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def Holds (x : Tape) (n : Nat) (a : State) := Window x n 4 (code a).testBit
def Op.load (o : Op) (s : Tape) := Rec.concat o.word.testBit o.width (Repeat.unscan o.past s)

variable {x s : Tape} {n : Nat} {a : State} {o : Op}

theorem enter (h : Holds x n a) (d : drop x (n+4)=o.load s) :
    Window x n (o.width+2+2) (o.seed a).testBit := by
  intro i hi
  by_cases l : i<4
  · exact (h i l).trans ((mask o a).1 ⟨i,l⟩).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤i by omega)
  rw [←Nat.add_assoc]
  change drop x (n+4) j=_
  rw [d,Op.load,Rec.concat,if_pos (by omega)]
  exact ((mask o a).2 ⟨j,by omega⟩).symm

theorem forward_ok {m : Nat} {v : Strip} (t : Nat) (h : Range.Inside x n m v) :
    Range.Inside (steps x t) n m (forward v t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

theorem execute (hn : 2≤n) (h : Holds x n a) (d : drop x (n+4)=o.load s) :
    Holds (steps x o.ticks) (n+o.width) (o.eval a) ∧
    drop (steps x o.ticks) (n+o.width+4)=s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 j] at h d ⊢
  have r := Range.inside (enter h d)
  have e := (packet o a)
  have g := free_ok r e.1
  have w := forward_ok o.ticks r
  constructor
  · intro i hi
    have u := w (o.width+i) (by omega)
    change fits (Range.readCell (o.output a) (o.width+i)) _=true at u
    rw [e.2 ⟨i,hi⟩] at u
    rw [Nat.add_assoc (j+2)]
    generalize (steps x o.ticks (j+2+(o.width+i)))=b at u ⊢
    generalize (code (o.eval a)).testBit i=v at u ⊢
    cases v <;> cases b <;> first | rfl | contradiction
  unfold Future at g
  rw [List.length_reverse,List.reverse_reverse] at g
  change trace (steps x o.ticks) (j+2+o.width+4) o.ticks=o.past at g
  rw [Repeat.before,g,show j+2+o.width+4=j+2+4+o.width by omega,
    Rec.split,d,Op.load,Rec.tail,Repeat.packed]

def branchRest (s : Tape) := Rec.concat (Nat.testBit 0x2b8) 11
  (Repeat.unscan (digits "21212121") s)

theorem branchWord (h : drop x (n+5)=branchRest s) :
    drop x (n+4)=(Op.branch (x (n+4))).load s := by
  have q (b : Bool) (i : Fin 11) :
      (0x2b8 : Nat).testBit i.val=(Op.branch b).word.testBit (i.val+1) := by
    decide +revert +kernel
  funext i
  cases i with
  | zero =>
    rw [drop,Nat.add_zero]
    cases x (n+4) <;> rfl
  | succ i =>
    rw [drop,show n+4+(i+1)=n+5+i by omega]
    change drop x (n+5) i=_
    rw [h,branchRest,Op.load,Op.past,Op.width,Rec.concat,Rec.concat]
    by_cases a : i<11
    · rw [if_pos a,if_pos (by omega)]
      exact q _ ⟨i,a⟩
    rw [if_neg a,if_neg (by omega),show i+1-12=i-11 by omega]

theorem branch (hn : 2≤n) (h : Holds x n a) (d : drop x (n+5)=branchRest s) :
    Holds (steps x 8) (n+12) ((Op.branch (x (n+4))).eval a) ∧
    drop (steps x 8) (n+16)=s := execute hn h (branchWord d)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
