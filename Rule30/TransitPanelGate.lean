import Rule30.Ruler

/-!
A, B, D are working bits. C is a spacer and is allowed to change.
The projected maps of the four physical sites have ten coefficients.
This family is closed under precomposition by a Rule 30 tick and
postcomposition by an arbitrary triangular instruction on A, B, D.
-/
namespace Rule30.Transit.Panel
open Ruler

structure Data where
  a : Bool
  b : Bool
  d : Bool
  deriving DecidableEq

structure Cells where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def cells (x : Row) (j : Int) : Cells := ⟨x j,x (j-1),x (j-2),x (j-3)⟩
def Cells.read (s : Cells) : Data := ⟨s.a,s.b,s.d⟩
def read (x : Row) (j : Int) := (cells x j).read
def listen (x : Row) (j : Int) := x (j-4)

def Cells.step (s : Cells) (u v : Bool) : Cells :=
  ⟨s.a ^^ (u || v),s.b ^^ (s.a || u),s.c ^^ (s.a || s.b),s.d ^^ (s.b || s.c)⟩

theorem tick (x : Row) (j : Int) :
    cells (frame x 1) j=(cells x j).step (x (j+1)) (x (j+2)) := by
  simp only [cells,Cells.step,frame,run,step,localRule]
  rw [show j+↑(Nat.succ 0)-1=j by omega,show j+↑(Nat.succ 0)=j+1 by omega,
    show j+1+1=j+2 by omega,show j-1+↑(Nat.succ 0)=j by omega,
    show j-2+↑(Nat.succ 0)=j-1 by omega,show j-3+↑(Nat.succ 0)=j-2 by omega,
    show j-1-1=j-2 by omega,show j-1+1=j by omega,show j-2-1=j-3 by omega,
    show j-2+1=j-1 by omega,Bool.or_comm (x (j-1)),Bool.or_comm (x (j-2))]

theorem hear (x : Row) (j : Int) :
    listen (frame x 1) j=(listen x j ^^ ((cells x j).d || (cells x j).c)) := by
  simp only [listen,cells,frame,run,step,localRule]
  rw [show j-4+↑(Nat.succ 0)=j-3 by omega,show j-3-1=j-4 by omega,show j-3+1=j-2 by omega]

structure Gate where
  a : Bool
  b : Bool → Bool
  d : Bool → Bool → Bool

def Gate.act (g : Gate) (s : Data) : Data :=
  ⟨s.a ^^ g.a,s.b ^^ g.b s.a,s.d ^^ g.d s.a s.b⟩

def Gate.id : Gate := ⟨false,fun _ => false,fun _ _ => false⟩

def Gate.follow (g h : Gate) : Gate :=
  ⟨g.a ^^ h.a,fun a => g.b a ^^ h.b (a ^^ g.a),
    fun a b => g.d a b ^^ h.d (a ^^ g.a) (b ^^ g.b a)⟩

theorem Gate.id_act (s : Data) : Gate.id.act s=s := by simp [act,id]

theorem Gate.composed (g h : Gate) (s : Data) : (g.follow h).act s=h.act (g.act s) := by
  simp only [Gate.follow,Gate.act,Bool.xor_assoc]

structure Code where
  a : Bool
  b : Bool → Bool
  d : Bool → Bool → Bool
  h : Bool → Bool
  i : Bool

def Code.act (q : Code) (s : Cells) : Data :=
  ⟨s.a ^^ q.a, s.b ^^ q.b s.a,
    s.d ^^ (q.d s.a s.b ^^ (s.c && (q.h s.a ^^ (s.b && q.i))))⟩

def Gate.code (g : Gate) : Code := ⟨g.a,g.b,g.d,fun _ => false,false⟩

theorem Gate.code_act (g : Gate) (s : Cells) : g.code.act s=g.act s.read := by
  simp [Gate.code,Code.act,Gate.act,Cells.read]

def Code.before (q : Code) (u v : Bool) : Code :=
  let f := fun a => a ^^ (u || v)
  let g := fun a b => b ^^ (a || u)
  ⟨(u || v) ^^ q.a,
    fun a => (a || u) ^^ q.b (f a),
    fun a b => b ^^ q.d (f a) (g a b) ^^
      ((a || b) && (q.h (f a) ^^ (g a b && q.i))),
    fun a => ! (q.h (f a) ^^ ((a || u) && q.i)), !q.i⟩

private theorem last_bit : ∀ b c d e f g h i : Bool,
    (d ^^ ((b ^^ g ^^ (e && (h ^^ ((b ^^ f) && i)))) ^^
      (c && ((!(h ^^ (f && i))) ^^ (b && !i))))) =
    (d ^^ (b || c) ^^ (g ^^ ((c ^^ e) && (h ^^ ((b ^^ f) && i))))) := by decide

theorem Code.precomposed (q : Code) (s : Cells) (u v : Bool) :
    (q.before u v).act s=q.act (s.step u v) := by
  simp only [Code.before,Code.act,Cells.step]
  rw [last_bit,← Bool.xor_assoc s.a,← Bool.xor_assoc s.b]

end Rule30.Transit.Panel
