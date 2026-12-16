import Rule30.HiddenTileHollyFourFifoData

/-! The four queue entries are ordinary Rule 30 site values. Three are
available at the boundary of each block. The oldest is available five
ticks later. Each instruction writes a bit into the youngest slot. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Fifo
open Recurrent (frame frame_add frame_zero)
open Rule30.Packet (evolve)

def head (x : Row) := !run x 5 22
def second (x : Row) := x 11
def third (x : Row) := x 9
def last (x : Row) := !x 0
def carryList : List Op → Row → Row
  | [],y => y
  | o::p,y => deck o (carryList p y)
def execute : List Op → Nibble → Nibble
  | [],i => i
  | o::p,i => execute p (next o i)
def visit (x : Row) (k : Nat) := frame x (50*k)

variable {x y : Row} {i : Nibble} {o : Op} {p : List Op}

theorem direct (i : Nibble) :
    28≤span (code i) ∧
    (!(evolve (shell (code i)) 5).testBit 17)=i.val.testBit 3 ∧
    (shell (code i)).testBit 11=i.val.testBit 2 ∧
    (shell (code i)).testBit 9=i.val.testBit 1 ∧
    (!(shell (code i)).testBit 0)=i.val.testBit 0 := by decide +revert +kernel

theorem Held.cells (g : Held x y i) :
    head x=i.val.testBit 3 ∧ second x=i.val.testBit 2 ∧
      third x=i.val.testBit 1 ∧ last x=i.val.testBit 0 := by
  obtain ⟨l,a,b,c,d⟩ := direct i
  have e := g.word.after (m:=18) 5 (by omega)
  exact ⟨(congrArg Bool.not (e 17 (by decide)).symm).trans a,
    (g.word 11 (by omega)).symm.trans b,(g.word 9 (by omega)).symm.trans c,
    (congrArg Bool.not (g.word 0 (by omega)).symm).trans d⟩

theorem update (i : Nibble) (o : Op) :
    (next o i).val.testBit 3=i.val.testBit 2 ∧
    (next o i).val.testBit 2=i.val.testBit 1 ∧
    (next o i).val.testBit 1=i.val.testBit 0 ∧
    (next o i).val.testBit 0=append o i := by decide +revert +kernel

theorem transfer (g : Held x (deck o y) i) :
    head (frame x 50)=second x ∧ second (frame x 50)=third x ∧
    third (frame x 50)=last x ∧ last (frame x 50)=append o i := by
  obtain ⟨a,b,c,d⟩ := (step g).cells
  obtain ⟨_,f,h,j⟩ := g.cells
  obtain ⟨r,s,t,u⟩ := update i o
  exact ⟨a.trans (r.trans f.symm),b.trans (s.trans h.symm),
    c.trans (t.trans j.symm),d.trans u⟩

theorem program (g : Held x (carryList p y) i) :
    Held (visit x p.length) y (execute p i) := by
  induction p generalizing x i with
  | nil => rw [visit,List.length_nil,Nat.mul_zero,frame_zero];exact g
  | cons a p ih =>
    rw [visit,List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,execute]
    exact ih (step (o:=a) (y:=carryList p y) g)

theorem join (p q : List Op) (y : Row) :
    carryList (p++q) y=carryList p (carryList q y) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,carryList,ih];rfl

theorem segment {q : List Op} (g : Held x (carryList (p++q) y) i) :
    Held (visit x p.length) (carryList q y) (execute p i) :=
  program (by rw [←join];exact g)

theorem four (i : Nibble) (a b c d : Op) :
    (execute [a,b,c,d] i).val.testBit 3=append a i := by
  simp only [execute]
  rw [(update _ d).1,(update _ c).2.1,(update _ b).2.2.1,(update _ a).2.2.2]

theorem reread {a b c d : Op} (g : Held x (carryList (a::b::c::d::p) y) i) :
    head (visit x 4)=last (visit x 1) := by
  have v := (segment (p:=[a,b,c,d]) (q:=p) g).cells.1
  have h := (transfer (o:=a) (y:=carryList (b::c::d::p) y) g).2.2.2
  exact (v.trans (four i a b c d)).trans h.symm

end Rule30.HiddenTile.Holly.Home.Four.Fifo
