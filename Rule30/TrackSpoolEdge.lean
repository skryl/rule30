import Rule30.TrackSpoolSkeletonRun

/-! At exactly 4^d+1 cold sites the next thinning has a different
outcome. The surviving singletons are a total offset of one quarter
stride. A group of four cold markers around one live site supplies
four consecutive ones in the sampled word. A plain live site supplies
one zero. This file verifies the sampling and concatenation laws. -/
namespace Rule30.TrackSpool.Edge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def pos (m i : Nat) := m*(4*i+2)

/-- Earlier singleton offsets are at most m. The input at stride
4m is therefore strictly inside the selected group. -/
structure Samples (m a b : Nat) (w v : Word) : Prop where
  low : a≤m
  high : b≤m
  size : a+w.length=4*m*v.length+b
  atBit : ∀i,i<v.length → w[pos m i-a]?=v[i]?

variable {m a b c i j n : Nat} {u v w z : Word}

theorem Samples.append (l : 0<m) (h : Samples m a b w v) (g : Samples m b c u z) :
    Samples m a c (w++u) (v++z) := by
  have t := h.size
  have f := g.size
  have p := h.low
  have q := h.high
  refine ⟨p,g.high,?_,?_⟩
  · rw [List.length_append,List.length_append,Nat.mul_add];omega
  intro i e
  rw [List.length_append] at e
  have r : pos m i=4*m*i+2*m := by
    rw [pos,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm m 4,Nat.mul_comm m 2]
  by_cases k : i<v.length
  · have s := Nat.mul_le_mul_left (4*m) (show i+1≤v.length by omega)
    rw [Nat.mul_succ] at s
    rw [List.getElem?_append_left (by omega),List.getElem?_append_left k,h.atBit i k]
  have d := Nat.mul_le_mul_left (4*m) (Nat.le_of_not_lt k)
  have y : pos m (i-v.length)=4*m*i-4*m*v.length+2*m := by
    rw [pos,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm m 4,Nat.mul_comm m 2,Nat.mul_sub]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (Nat.le_of_not_lt k),
    show pos m i-a-w.length=pos m (i-v.length)-b by omega,g.atBit _ (by omega)]

theorem skip (l : a≤m) : Samples m a m (Choice.zeros (m-a)) [] := by
  refine ⟨l,Nat.le_refl _,?_,by simp⟩
  simp [Choice.zeros];omega

theorem blank (l : a≤m) (p : 0<m) :
    Samples m a a (Choice.zeros (4*m)) [false] := by
  refine ⟨l,l,?_,?_⟩
  · simp [Choice.zeros];omega
  intro i e
  have t : i=0 := by simp at e;omega
  rw [t,Choice.zeros,List.getElem?_replicate,if_pos (by unfold pos;omega)];rfl

theorem pairBit (l : j<2*n) (a : j%2=1) : (letters n)[j]?=some true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    match j with
    | 0 => contradiction
    | 1 => rfl
    | j+2 => exact ih (by omega) (by omega)

def marker (m : Nat) := [false]++(letters (8*m)++[false])

theorem lit (l : a+2≤m) (q : a%2=0) :
    Samples m a (a+2) (marker m) (Lanes.ones 4) := by
  have t : (letters (8*m)).length=16*m := by
    rw [letters,width,show pair.length=2 from rfl];omega
  refine ⟨by omega,l,?_,?_⟩
  · simp [marker,t,Lanes.ones];omega
  intro i g
  have e : i<4 := g
  have h := Nat.mul_le_mul_left m (show 4*i+2≤14 by omega)
  have p := Nat.mul_le_mul_left m (show 2≤4*i+2 by omega)
  have u : pos m i%2=0 := by
    rw [pos,show 4*i+2=(2*i+1)*2 by omega,←Nat.mul_assoc];omega
  have bound : 2*m≤pos m i ∧ pos m i≤14*m := by unfold pos;omega
  rw [marker,List.getElem?_append_right (by simp;omega),List.length_singleton,
    List.getElem?_append_left (by omega),pairBit (by omega) (by omega),
    Lanes.ones,List.getElem?_replicate,if_pos e]

theorem extract (h : Samples (2^i) 0 (2^i) w v) :
    machine.state (false,w) (i+2)=(false,v.flatMap (Track.emit payload)) := by
  have g : w.length=2^i*(4*v.length+1) := by
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm (2^i) 4]
    simpa using h.size
  obtain ⟨u,r,e,p⟩ := Track.residue payload w i v.length g
  have a : u=v := by
    apply List.ext_getElem e
    intro j l k
    have b := h.atBit j k
    rw [Nat.sub_zero] at b
    have q := (p j).trans b
    rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem k] at q
    exact Option.some.inj q
  rw [a] at r;exact r

end Rule30.TrackSpool.Edge
