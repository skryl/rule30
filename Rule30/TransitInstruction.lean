import Rule30.Ruler

/-!
A pair of adjacent right-moving cells is a two-bit register. On
each pass the next 2n cells to its right choose a triangular reversible
instruction for n ticks. Subsequent instructions are determined by the
updated neighboring cells. There is no external control input.
-/
namespace Rule30.Transit.Instruction
open Ruler

structure Block where
  a : Bool
  b : Bool
  deriving DecidableEq

structure Op where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

/-- First bit a is nearer the right-hand program. -/
def read (x : Row) (j : Int) : Block := ⟨x (j+1),x j⟩

def Op.act (q : Op) (v : Block) : Block :=
  ⟨v.a ^^ q.a, v.b ^^ (if v.a then q.c else q.b)⟩

def Op.inverse (q : Op) : Op :=
  if q.a then ⟨true,q.c,q.b⟩ else q

theorem Op.undo (q : Op) (v : Block) : q.inverse.act (q.act v) = v := by
  obtain ⟨a,b,c⟩ := q
  obtain ⟨d,e⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem Op.unique (f g : Op) (h : ∀ v, f.act v = g.act v) : f=g := by
  obtain ⟨a,b,c⟩ := f
  obtain ⟨u,v,w⟩ := g
  have s := h ⟨false,false⟩
  have t := h ⟨true,false⟩
  simp [act] at s t
  rw [s.1,s.2,t.2]

def Op.extend (q : Op) (y z : Bool) : Op :=
  ⟨q.a ^^ (y || z), q.b ^^ (q.a || y), q.c ^^ ((!q.a) || y)⟩

def decode (x : Row) (j : Int) : Nat → Op
  | 0 => ⟨false,false,false⟩
  | n+1 => (decode x j n).extend (frame x n (j+2)) (frame x n (j+3))

private theorem Op.tick (q : Op) (v : Block) (y z : Bool) :
    (q.extend y z).act v =
      ⟨localRule (q.act v).a y z, localRule (q.act v).b (q.act v).a y⟩ := by
  cases h : v.a <;> simp [extend,act,h,localRule,Bool.xor_assoc]

private theorem update (x : Row) (j : Int) :
    read (frame x 1) j =
      ⟨localRule (read x j).a (x (j+2)) (x (j+3)),localRule (read x j).b (read x j).a (x (j+2))⟩ := by
  simp [read,frame,run,step,Int.add_assoc]
  rw [show j+2-1=j+1 by omega]

theorem execute (x : Row) (j : Int) (n : Nat) :
    read (frame x n) j = (decode x j n).act (read x j) := by
  induction n with
  | zero => simp [origin,decode,Op.act,read]
  | succ n ih =>
    rw [add,update,ih,decode,Op.tick]

/-- Independence of every data bit and locality on a bounded program. -/
theorem decode.local {x y : Row} {j : Int} {n : Nat}
    (agree : ∀ i, j+2 ≤ i → i<j+2+2*n → x i=y i) : decode x j n=decode y j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [decode,decode,ih (fun i h k => agree i h (by omega))]
    congr 1 <;> apply light_cone <;> intro i l u <;> apply agree <;> omega

/-- The second pass uses the first output. Both programs are physical
functions of the original 4n cells to the right of the data. -/
def Pair (x : Row) (j : Int) (n : Nat) (v : Block) (f g : Op) :=
  read x j=v ∧ decode x j n=f ∧ decode (frame x n) j n=g

variable {x y : Row} {j : Int} {n : Nat} {v : Block} {f g : Op}

theorem Pair.runs (h : Pair x j n v f g) :
    read (frame x n) j=f.act v ∧ read (frame x (n+n)) j=g.act (f.act v) := by
  have a : read (frame x n) j=f.act v := by rw [execute,h.1,h.2.1]
  exact ⟨a,by rw [add,execute,h.2.2,a]⟩

theorem Pair.transfer (h : Pair x j n v f g)
    (closed : ∀ i, j+2 ≤ i → i<j+2+4*n → x i=y i) :
    Pair y j n (read y j) f g := by
  refine ⟨rfl,?_,?_⟩
  · rw [← h.2.1]
    exact (decode.local (fun i l u => closed i l (by omega))).symm
  rw [← h.2.2]
  symm
  apply decode.local
  intro i l u
  apply light_cone
  intro k a b
  exact closed k (by omega) (by omega)

end Rule30.Transit.Instruction
