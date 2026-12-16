import Rule30.MovingReelThreadPairLoad

/-!
Rebase the block to the three Drum sites. On the initial orbit
these coordinates begin after 95 ticks, 43 sites west. After the
rebase the input is at −1, the dual at 0 on tick 7 and the
transmitted bit at −1 on tick 8.
-/
namespace Rule30.MovingReel.ThreadPair
open ForwardLoom.Braid (view view_run)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def stage (z : Row) := view (run z 17) (-7)
def start (a b : Bool) := stage (installed a b)
def reverse (z : Row) : Row := fun i=>if i= -1 then !(z i) else z i
def move (z : Row) (d : Bool) :=
  if d then view (run (reverse (run z 8)) 31) (-18) else view (run z 39) (-18)

def Ready (z : Row) (a b : Bool) :=
  ∃v s,Live v s ∧ z=stage v ∧ front s=a ∧ backBit s=b

theorem startRow (a b : Bool) : Ready (start a b) a b := by
  refine ⟨_,_,initial a b,rfl,?_⟩
  cases a <;> cases b <;> decide +kernel

theorem base (a b : Bool) : start a b=view (run (seed a b) 95) (-43) := by
  funext j
  rw [start,stage,installed,view_run,view,view,view,←run_add,
    show (-36:Int)+(-7+j)= -43+j by omega]

theorem shifted (z : Row) : reverse (run (stage z) 8)=view (toggle (run z 25)) (-7) := by
  funext i
  rw [stage,view_run,←run_add]
  simp only [view,reverse,toggle,show (-7:Int)+i= -8 ↔ i= -1 by omega]

theorem cycle (z : Row) (d : Bool) : move (stage z) d=stage (after z d) := by
  funext i
  cases d
  · rw [move,if_neg (by decide),after,normal,stage,stage,view_run,view_run,view,view,view,view,
      ←run_add,←run_add,show (-7:Int)+(-18+i)= -18+(-7+i) by omega]
  rw [move,if_pos rfl,shifted,after,late,stage,view_run,view_run,view,view,view,view,
    ←run_add,show (-7:Int)+(-18+i)= -18+(-7+i) by omega]

variable {z : Row} {a b : Bool}

theorem Ready.send (h : Ready z a b) (d : Bool) : Ready (move z d) b (a ^^ d) := by
  obtain ⟨v,s,e,rfl,rfl,rfl⟩ := h
  exact ⟨_,_,(e.along d).1,cycle v d,exchange s d⟩

theorem Ready.read (h : Ready z a b) :
    z (-1)=a ∧ run z 7 0=(!a) ∧ run z 8 (-1)=a := by
  obtain ⟨v,s,e,rfl,rfl,rfl⟩ := h
  have f := (e.along false).2
  rw [normal,normal,normal] at f
  rw [stage,view_run,view_run,view,view,view,←run_add,←run_add]
  exact f

theorem periodic :
    ∃s r : Nat,0<r ∧ s+r≤2^78 ∧
      ∀a b j,j≤(-59:Int)-s → seed a b (j-r)=seed a b j := by
  have w : West (seed false false) := fun j l=>by rw [seed,if_pos l]
  have h := (load (check false false).1 w
    (show Center.Reverse.word (seed false false) (-1) 54=source false false by decide +kernel)).1
  have f := determines (r:=seed false false) (a:= -59) (d:=57) (by decide)
    (t:=39) (s:=0) (by decide) (by
      intro i l
      have v := h (i+57) (by omega)
      rw [view,show (-18:Int)+(i+57)=i+39 by omega] at v
      rw [right,right,run,Int.natCast_zero,Int.add_zero]
      change run (seed false false) 39 (i+39)=seed false false (i+57)
      rw [v,seed,if_pos (by omega)])
  obtain ⟨s,r,p,q,g⟩ := f.repeats
  refine ⟨s,r,p,q,fun a b j l=>?_⟩
  rw [independent a b false false _ (by omega) (by omega),
    independent a b false false j (by omega) (by omega),g j l]

end Rule30.MovingReel.ThreadPair
