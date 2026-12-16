import Rule30.DrumPocketLoad

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! At each three-pin interface send the front bit and rotate, or
hold both bits with no pulse, or silently exchange the bits. -/
open ThreadPair (stage move cycle select)

def Ready (z p : Row) (a b : Bool) :=
  ∃v s,West v p ∧ Data v s ∧ z=stage v ∧ front s=a ∧ backBit s=b

def transfer (c : Op) (d a b : Bool) : Bool × Bool :=
  match c with
  | .send => (b,a ^^ d)
  | .hold => (a,b)
  | .skip => (b,a)

theorem order (c : Op) (s : Slot) (d : Bool) :
    (front (next c s d),backBit (next c s d))=transfer c d (front s) (backBit s) := by
  cases c <;> cases s <;> cases d <;> decide +kernel

def base (z : Row) := stage (installed z)

theorem beginAt (p : Row) (a b : Bool) : Ready (base (boot p a b)) p a b := by
  have h := start p a b
  refine ⟨_,_,h.1,h.2,rfl,?_⟩
  cases a <;> cases b <;> decide +kernel

theorem align (z : Row) : base z=view (run z 95) (-43) := by
  funext j
  rw [base,stage,installed,view_run,view,view,view,←run_add,
    show (-36:Int)+(-7+j)= -43+j by omega]

variable {z p : Row} {a b : Bool} {c : Op}

theorem Ready.active (h : Ready z (field c p) a b) (d : Bool) :
    Ready (move z (flip c d)) p (transfer c d a b).1 (transfer c d a b).2 := by
  obtain ⟨v,s,w,l,rfl,rfl,rfl⟩ := h
  have f := advance w l d
  rw [←order]
  exact ⟨_,_,f.1,f.2.1,cycle v _,rfl,rfl⟩

theorem Ready.read (h : Ready z (field c p) a b) :
    z (-1)=output c a ∧ run z 7 0=(!(output c a)) ∧ run z 8 (-1)=output c a := by
  obtain ⟨v,s,w,l,rfl,rfl,rfl⟩ := h
  have f := (advance w l false).2.2
  rw [stage,view_run,view_run,view,view,view,←run_add,←run_add]
  exact f

end Rule30.MovingReel.Pocket
