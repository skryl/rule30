import Rule30.TwoSixCellArray

/-!
A finite collection of cones for one instruction. Slot zero is
a look-ahead halt bit. Next comes a one-hot destination, then three
bits for each digit from lowest to highest. Every output slot is
at the same offset, independent of the program and the operands.
-/
namespace Rule30.Two.Six.Cell
open Ray (Label Table)

def operation {Q : Type} : Instr Q → Mode
  | .incX _ => .twice
  | .incY _ => .triple
  | .decX _ _ => .half
  | .decY _ _ => .third
  | .halt => .stay

def dest {Q : Type} (q : Q) (s : Bool) : Instr Q → Q
  | .incX a | .incY a => a
  | .decX a b | .decY a b => if s then a else b
  | .halt => q

theorem chosen_mode {Q : Type} (q : Q) (r : Instr Q) (d : Nat) (h : d<6) :
    let s := pass (operation r) d
    (dest q s r,active (operation r) s)=select q d r := by
  have low : ∀ i : Fin 6, pass .half i.val=decide (i.val%2=0) ∧
      pass .third i.val=decide (i.val%3=0) := by decide +kernel
  obtain ⟨a,b⟩ := low ⟨d,h⟩
  change pass .half d=_ at a
  change pass .third d=_ at b
  cases r <;> simp [dest,operation,select,active,a,b] <;> first | rfl | split <;> rfl

variable {m : Nat}

structure Job (m : Nat) where
  p : Table m
  q : Label m
  xs : List Nat

namespace Job
variable (j : Job m)

def mode := operation (j.p j.q)
def low := data j.xs 0
def answer := pass j.mode j.low
def label (s : Bool) := dest j.q s (j.p j.q)
def alarm (s : Bool) := Ray.done (j.p (j.label s))
def count := m+2+3*(j.xs.length+1)
def tile (i : Nat) (u : Fin 3) :=
  part j.mode j.low (prev (data j.xs) i) (data j.xs i) (data j.xs (i+1)) u

def top (i : Nat) (s : Bool) :=
  if i=0 then j.alarm s else decide (i-1=(j.label s).val)

def parts (k : Nat) : Part :=
  if k<m+2 then copy j.mode j.low (j.top k true) (j.top k false)
  else
    let u := k-(m+2)
    j.tile (u/3) ⟨u%3,by omega⟩

def seed := install j.count j.parts

def View (x : Row) (s : Bool) := ∀ k, k<j.count → read x k=(j.parts k).output s

theorem replicated (k : Nat) : (j.parts k).flag=j.answer := by
  rw [parts]
  split
  · rfl
  · exact part_flag _ _ _ _ _ _

theorem flags (k : Nat) (l : k<j.count) : pulse (run j.seed 1) k=j.answer :=
  (wire j.parts l).trans (j.replicated k)

theorem physical : j.View (run j.seed 8) j.answer := by
  intro k l
  rw [seed,chosen j.parts l,j.replicated]

theorem replace (s : Bool) : j.View (run (switch (run j.seed 1) j.count (fun _ => s)) 7) s :=
  fun _ l => selected j.parts _ l

variable {j} {x : Row} {s : Bool}

theorem View.first (h : j.View x s) (i : Nat) (l : i<m+2) :
    read x i=j.top i s := by
  rw [h i (by unfold count;omega),parts,if_pos l,copy_output]
  cases s <;> rfl

theorem View.halt (h : j.View x s) : x 8=j.alarm s := h.first 0 (by omega)

theorem View.pc (h : j.View x s) (i : Nat) (l : i≤m) :
    read x (i+1)=decide (i=(j.label s).val) := by
  rw [h.first _ (by omega),top,if_neg (by omega),Nat.add_sub_cancel]

theorem View.digit (h : j.View x s) (v : Allowed j.xs) (g : allowed j.mode s)
    (i : Nat) (l : i≤j.xs.length) (u : Fin 3) :
    read x (m+2+3*i+u.val)=(update (active j.mode s) (data j.xs) i).testBit u.val := by
  have a : prev (data j.xs) i<6 := by cases i with
    | zero => exact (by decide : 0<6)
    | succ k => exact v k
  rw [h _ (by unfold count;omega),parts,if_neg (by omega)]
  dsimp only
  have e : (⟨(m+2+3*i+u.val-(m+2))%3, by omega⟩ : Fin 3)=u := Fin.ext (by simp only;omega)
  rw [e,show (m+2+3*i+u.val-(m+2))/3=i by omega,tile,part_output _ _ _ _ _ _ _ g a (v _) (v _)]
  rfl

end Job
end Rule30.Two.Six.Cell
