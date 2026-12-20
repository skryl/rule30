import Rule30.LampStopQuintRailRun
import Rule30.LampStopQuintTwinScript

/-!
A mixed instruction stream for one ordinary orbit. A gate consumes
the live bit and a fresh operand. A counter block uses the live bit
as its initial marker, runs a prescribed sequence of arithmetic
operations and returns its physical zero test. The next instruction
can be either kind. No instruction needs a second copy of the bit.
-/
namespace Rule30.LampStop.Quint.Mixed
open Grid.Revisit.ClockRail.Machine
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1700000

inductive Op
  | gate (t : Twin.Table) (o : Bool)
  | rail (v : RailPort.Program)
  deriving DecidableEq

def Op.ticks : Op → Nat
  | .gate _ _ => 70
  | .rail v => RailPort.ticks v

def Op.shift : Op → Int
  | .gate _ _ => -28
  | .rail v => ↑(RailPort.ticks v)-↑(RailPort.width v)

def Op.eval : Op → Bool → Bool
  | .gate t o,b => Twin.output t b o
  | .rail v,b => RailPort.result v b

def Op.ok : Op → Bool → Prop
  | .gate _ _,_ => True
  | .rail v,b => RailPort.Valid v b

def Op.stock : Op → Int → Row → Row
  | .gate t o,j,y => Twin.install j t o y
  | .rail v,j,y => RailPort.stock j v y

abbrev Script := List Op
def age (v : Script) := (v.map Op.ticks).sum
def delta (v : Script) := (v.map Op.shift).sum
def eval : Script → Bool → Bool
  | [],b => b
  | a::v,b => eval v (a.eval b)
def Valid : Script → Bool → Prop
  | [],_ => True
  | a::v,b => a.ok b ∧ Valid v (a.eval b)
def supply (z : Row) (j : Int) : Script → Row
  | [] => z
  | a::v => a.stock j (supply z (j+a.shift) v)
def board (z : Row) (j : Int) (v : Script) (b : Bool) := face j (branch b) (supply z j v)

variable {x y z : Row} {a : Op} {b : Bool} {j : Int} {u v : Script}

theorem step (h : Fits x j (board z j (a::v) b)) (l : a.ok b) :
    Fits (run x a.ticks) (j+a.shift) (board z (j+a.shift) v (a.eval b)) := by
  cases a with
  | gate t o =>
    rw [show j+(Op.gate t o).shift=j-28 by rw [Op.shift];omega]
    rw [board,supply,show j+(Op.gate t o).shift=j-28 by rw [Op.shift];omega] at h
    exact (Twin.gate h).2.1
  | rail r =>
    have s : j+(Op.rail r).shift=RailPort.target j r := by
      rw [Op.shift,RailPort.target]
      omega
    rw [board,supply,s] at h
    rw [s]
    exact RailPort.execute h l

theorem age_cons (a : Op) (v : Script) : age (a::v)=a.ticks+age v := by
  simp [age]

theorem delta_cons (a : Op) (v : Script) : delta (a::v)=a.shift+delta v := by
  simp [delta]

theorem age_append (u v : Script) : age (u++v)=age u+age v := by
  induction u with
  | nil => simp [age]
  | cons a u ih => rw [List.cons_append,age_cons,age_cons,ih];omega
theorem delta_append (u v : Script) : delta (u++v)=delta u+delta v := by
  induction u with
  | nil => simp [delta]
  | cons a u ih => rw [List.cons_append,delta_cons,delta_cons,ih];omega

theorem valid_append (u v : Script) (b : Bool) :
    Valid (u++v) b ↔ Valid u b ∧ Valid v (eval u b) := by
  induction u generalizing b with
  | nil => simp [Valid,eval]
  | cons a u ih => rw [List.cons_append,Valid,Valid,eval,ih,and_assoc]

theorem eval_append (u v : Script) (b : Bool) : eval (u++v) b=eval v (eval u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,eval,eval,ih]

theorem through (h : Fits x j (board z j (u++v) b)) (g : Valid u b) :
    Fits (run x (age u)) (j+delta u) (board z (j+delta u) v (eval u b)) := by
  induction u generalizing x j b with
  | nil => simpa [age,delta,run,eval] using h
  | cons a u ih =>
    rw [List.cons_append] at h
    rw [Valid] at g
    rw [age_cons,delta_cons,run_add,←Int.add_assoc,eval]
    exact ih (step h g.1) g.2

theorem execute (h : Fits x j (board z j v b)) (g : Valid v b) :
    Fits (run x (age v)) (j+delta v) (face (j+delta v) (branch (eval v b)) z) := by
  exact through (v:=[]) (by rw [List.append_nil];exact h) g

theorem input (h : Fits x j (board z j v b)) : x (j-4)=b := by
  rw [h _ (by omega),board,face,if_neg (by omega),if_pos (by omega),
    show (j-4-(j-13)).toNat=9 by omega]
  cases b <;> rfl

theorem read (h : Fits x j (board z j (u++v) b)) (g : Valid u b) :
    run x (age u) (j+delta u-4)=eval u b :=
  input (through h g)

theorem one_site (j : Int) (z : Row) (v : Script) (b c : Bool) :
    put (board z j v b) (j-4) c=board z j v c := by
  funext i
  rw [put,board,board,face,face]
  by_cases p : i<j-13
  · rw [if_neg (by omega),if_pos p,if_pos p]
  rw [if_neg p,if_neg p]
  by_cases l : i≤j
  · rw [if_pos l,if_pos l]
    have q : ∀b c, ∀n : Fin 14,
        (if n.val=9 then c else (initial (branch b)).bits.testBit n.val)=
          (initial (branch c)).bits.testBit n.val := by decide +kernel
    simp only [show (i=j-4)=((i-(j-13)).toNat=9) by apply propext;omega]
    exact q b c ⟨(i-(j-13)).toNat,by omega⟩
  rw [if_neg (by omega),if_neg l,if_neg l]

end Rule30.LampStop.Quint.Mixed
