import Rule30.TrackSpoolEdgeDecode

/-! Building fixed-width cells. A pair of cold markers bracketing
n live sites emits 4n equal bits in the residue. The bit is fixed
by the incoming singleton offset. A cell can therefore exchange
a single pair of input sites while keeping both length and total
cold population fixed. -/
namespace Rule30.TrackSpool.Edge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def gate (n : Nat) := false::(Lanes.ones n ++ [false])
def uniform (a n : Nat) := List.replicate (4*n) (decide (a%2=0))

def Blocks (m a b : Nat) (bs v : Word) :=
  ∃w,machine.walk true false (bs.flatMap (span m))=(false,w) ∧ Samples m a b w v

variable {m a b c i j n : Nat} {u v w z : Word}

theorem Blocks.append (l : 0<m) (h : Blocks m a b u v) (g : Blocks m b c w z) :
    Blocks m a c (u++w) (v++z) := by
  obtain ⟨x,e,p⟩ := h
  obtain ⟨y,f,q⟩ := g
  refine ⟨x++y,?_,p.append l q⟩
  rw [List.flatMap_append,Weave.Machine.append,e]
  dsimp only
  rw [f]

theorem Blocks.plain (p : 0<m) (l : a≤m) (n : Nat) :
    Blocks m a a (Lanes.ones n) (Choice.zeros n) := by
  have g : Blocks m a a [true] [false] := ⟨_,single m false,blank l p⟩
  induction n with
  | zero => exact ⟨[],rfl,l,l,by simp [Choice.zeros],by simp [Choice.zeros]⟩
  | succ n ih => exact g.append p ih

theorem pairAt (l : j<2*n) : (letters n)[j]?=some (decide (j%2=1)) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    match j with
    | 0 | 1 => rfl
    | j+2 =>
      rw [show (j+2)%2=j%2 by omega]
      exact ih (by omega)

theorem wave (l : a+1≤m) (n : Nat) :
    Samples m a (a+1) ([false]++letters (8*m*n)) (uniform a n) := by
  have t : (letters (8*m*n)).length=16*(m*n) := by
    rw [letters,TrackSpool.width,show pair.length=2 from rfl,←Nat.mul_assoc,
      ←Nat.mul_assoc,Nat.mul_assoc (2*8)]
  refine ⟨by omega,l,?_,?_⟩
  · rw [List.length_append,List.length_singleton,t,uniform,List.length_replicate,
      ←Nat.mul_assoc (4*m) 4 n,Nat.mul_right_comm 4 m 4,Nat.mul_assoc (4*4)];omega
  intro i g
  rw [uniform,List.length_replicate] at g
  have h := Nat.mul_le_mul_left m (show 4*i+2≤16*n by omega)
  rw [Nat.mul_left_comm] at h
  have p := Nat.mul_le_mul_left m (show 2≤4*i+2 by omega)
  have u : pos m i%2=0 := by
    rw [pos,show 4*i+2=(2*i+1)*2 by omega,←Nat.mul_assoc];omega
  have bound : 2*m≤pos m i ∧ pos m i≤16*(m*n) := by unfold pos;omega
  rw [List.getElem?_append_right (by simp;omega),List.length_singleton,
    pairAt (by rw [Nat.mul_assoc 8 m n];omega),
    uniform,List.getElem?_replicate,if_pos g]
  exact congrArg some (decide_eq_decide.mpr (by omega))

theorem bright (m n : Nat) : (Lanes.ones n).flatMap (span m)=letters (4*m*n) := by
  induction n with
  | zero => rw [Nat.mul_zero];rfl
  | succ n ih =>
    rw [show Lanes.ones (n+1)=true::Lanes.ones n from rfl,List.flatMap_cons,ih,
      span,if_pos rfl,Line.extend,Nat.mul_succ,Nat.add_comm]

theorem Blocks.cross (l : a+1≤m) (n : Nat) : Blocks m a (a+1) (gate n) (uniform a n) := by
  refine ⟨_,?_,wave l n⟩
  rw [gate,List.flatMap_cons,List.flatMap_append,bright]
  change machine.walk true false ([false]++(letters (4*m*n)++[false]))=_
  rw [Weave.Machine.append,show machine.walk true false [false]=(true,[false]) from rfl]
  dsimp only
  rw [Weave.Machine.append,active,show 4*m*n*2=8*m*n by
    rw [Nat.mul_right_comm];congr 1;omega]
  dsimp only
  rw [show machine.walk true true [false]=(false,[]) from rfl]
  simp

def cell (b : Bool) : Word :=
  Lanes.ones 10 ++ (b::(Lanes.ones 5 ++ [false,false,false,true,!b]))

theorem Blocks.cell (l : a+2≤m) (h : a%2=1) (b : Bool) :
    Blocks m a (a+2) (Edge.cell b) ((sequenceCode b).flatMap value) := by
  have p : 0<m := by omega
  have x := Blocks.cross (show a+1≤m by omega)
  have y := Blocks.cross (show a+1+1≤m by omega)
  have e : uniform a 5=Choice.zeros 20 := by
    rw [uniform,decide_eq_false (by omega)];rfl
  have f : uniform (a+1) 1=Lanes.ones 4 := by
    rw [uniform,decide_eq_true (by omega)];rfl
  cases b
  · have g := ((Blocks.plain p (show a≤m by omega) 10).append p (x 5)).append p
      ((y 0).append p (Blocks.plain p (show a+2≤m by omega) 2))
    rw [e] at g
    exact g
  have g := ((Blocks.plain p (show a≤m by omega) 16).append p (x 0)).append p (y 1)
  rw [f] at g
  exact g

end Rule30.TrackSpool.Edge
