import Rule30.TrackSpoolEdgeBlocks

/-! Fixed two-rail encoding on the sharp boundary. The target
phase and tape length determine the geometry and time. No true
bit count appears in the placement. Every data bit occupies two
complementary positions in a block of 21 useful symbols. -/
namespace Rule30.TrackSpool.Edge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def finalOffset (n : Nat) := 1+2*n
def padding (m n : Nat) := Choice.zeros ((m-finalOffset n)*2)
def suffix (m n : Nat) (p : Bool) := Lanes.ones (tail p) ++ padding m n
def body (m : Nat) (p : Bool) (v : Word) :=
  gate 0 ++ (Lanes.ones 15 ++ (v.flatMap cell ++ suffix m v.length p))
def fixed (d : Nat) (p : Bool) (v : Word) := false::body (quarter d) p v
def Fits (d n : Nat) := 0<d ∧ finalOffset n≤quarter d

variable {m a d n : Nat} {v : Word}

theorem Blocks.cells (l : a+2*v.length≤m) (h : a%2=1) :
    Blocks m a (a+2*v.length) (v.flatMap Edge.cell) ((v.flatMap sequenceCode).flatMap value) := by
  induction v generalizing a with
  | nil =>
    simp only [List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    exact ⟨[],rfl,l,l,by simp,by simp⟩
  | cons b v ih =>
    rw [List.length_cons] at l
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_append,List.length_cons,
      show a+2*(v.length+1)=a+2+2*v.length by omega]
    exact (Blocks.cell (by omega) h b).append (by omega) (ih (by omega) (by omega))

theorem Blocks.finish (l : a≤m) :
    Blocks m a m (Choice.zeros ((m-a)*2)) [] := by
  refine ⟨_,?_,skip l⟩
  rw [pad,Second.zeroWalk]

theorem nothing (n : Nat) : (Choice.zeros n).flatMap value=Choice.zeros n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show Choice.zeros (n+1)=false::Choice.zeros n from rfl,List.flatMap_cons,ih];rfl

theorem build (p : Bool) (h : finalOffset v.length≤m) :
    Blocks m 0 m (body m p v) ((instructions p v).flatMap value) := by
  have e : 1≤m := by unfold finalOffset at h;omega
  have a := Blocks.cross (show 0+1≤m by omega) 0
  have b := Blocks.plain (show 0<m by omega) e 15
  have c := Blocks.cells (v:=v) (a:=1) h rfl
  have f := Blocks.plain (show 0<m by omega) h (tail p)
  have g := f.append (by omega) (Blocks.finish h)
  rw [List.append_nil] at g
  rw [instructions,List.flatMap_append,List.flatMap_append,nothing,nothing]
  have z := a.append (by omega) (b.append (by omega) (c.append (by omega) g))
  exact z

theorem agendaAt (p : Bool) (h : Fits d v.length) :
    machine.state (true,Depth.word d 0 (fixed d p v)) (3*d+3)=(false,agenda p v) := by
  obtain ⟨w,g,s⟩ := build p h.2
  have f := extract (i:=2*d-1) s
  rw [blocks,slots] at f
  have t : machine.state (true,Depth.word d 0 (fixed d p v)) (d+1+1)=(false,w) := by
    rw [Weave.Machine.state,Cross.stateAt d _ (Nat.le_refl _),word h.1]
    change machine.walk true true ([false]++((body (quarter d) p v).flatMap (span (quarter d))))=_
    rw [Weave.Machine.append,show machine.walk true true [false]=(false,[]) from rfl]
    dsimp only
    rw [g];rfl
  have e := h.1
  rw [show 3*d+3=d+1+1+(2*d-1+2) by omega,Weave.Machine.advance,t,f]

theorem load (p : Bool) (h : Fits d v.length) :
    machine.state (true,Depth.word d 0 (fixed d p v)) (3*d+8)=(p,false::v) := by
  rw [show 3*d+8=3*d+3+5 by omega,Weave.Machine.advance,agendaAt p h,decode]

theorem cellSize (b : Bool) : (cell b).length=21 ∧ (cell b).count false=4 := by
  cases b <;> decide

theorem cellsSize (v : Word) :
    (v.flatMap cell).length=21*v.length ∧ (v.flatMap cell).count false=4*v.length := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    rw [List.flatMap_cons,List.length_append,List.count_append,(cellSize b).1,(cellSize b).2,
      ih.1,ih.2,List.length_cons];omega

theorem length (d : Nat) (p : Bool) (v : Word) :
    (fixed d p v).length=18+21*v.length+tail p+(quarter d-finalOffset v.length)*2 := by
  simp [fixed,body,gate,suffix,padding,Lanes.ones,Choice.zeros,(cellsSize v).1];omega

theorem count (p : Bool) (h : Fits d v.length) :
    (fixed d p v).count false=2^(2*d)+1 := by
  rw [←twice h.1]
  have g := h.2
  simp [fixed,body,gate,suffix,padding,Lanes.ones,Choice.zeros,List.count_append,
    List.count_replicate,(cellsSize v).2]
  unfold finalOffset at *;omega

end Rule30.TrackSpool.Edge
