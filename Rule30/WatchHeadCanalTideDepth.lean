import Rule30.WatchHeadCanalTideVeto

/-! Hold the total length and generated payload fixed while
varying both the number of complete active halving passes and
the order of independent neutral symbols. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state)

def levels (d : Nat) := 2^d-1
def batch (r D : Nat) := 14*(r+4*2^D+2)
def extend (xs : Bits) (D d : Nat) := xs++List.replicate (4*(2^D-2^d)) false
def word (xs : Bits) (D d : Nat) (b : Bool) := raw (extend xs D d) (levels d) b
def date (N d : Nat) := N+56*2^d+14*d+3
def finalTape : Bits := [true,false,false,false,false,true,false,false,false,false,false]

variable (xs : Bits) (D d : Nat) (b : Bool)

theorem depthCount : Depth.rounds (levels d)=d := (Depth.arbitrary d).1

theorem batchSize (h : d≤D) :
    size (extend xs D d).length (levels d)=batch xs.length D := by
  have := Nat.pow_le_pow_right (by decide : 0<2) h
  have := Nat.two_pow_pos d
  rw [size,extend,List.length_append,List.length_replicate,Ratio.size,batch,levels]
  omega

theorem widthAt (h : d≤D) : (word xs D d b).length=batch xs.length D := by
  rw [word,length,batchSize xs D d h]

theorem dateEq (h : d≤D) :
    index (extend xs D d).length (levels d)=date (batch xs.length D) d := by
  have g := batchSize xs D d h
  rw [size] at g
  rw [index,Ratio.index,Ratio.delay,levels,(Depth.arbitrary d).1,(Depth.arbitrary d).2,date]
  unfold levels at g
  have := Nat.two_pow_pos d
  omega

theorem payload : Ratio.payload (levels d)=finalTape := by
  rw [Ratio.payload,Ratio.half,levels,(Depth.arbitrary d).2]
  rfl

theorem finalState (h : d≤D) :
    state program (word xs D d true) (date (batch xs.length D) d)=atPhase 3 finalTape := by
  rw [word,←dateEq xs D d h,generated,payload]

theorem dateOrder (N : Nat) {i j : Nat} (e : i<j) : date N i<date N j := by
  have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt e)
  unfold date
  omega

theorem unique {ys : Bits} {k : Nat} (l : xs.length=ys.length) (h : d≤D) (a : k≤D)
    (u : time (extend xs D d) (levels d)=time (extend ys D k) (levels k) ∨
      mouth (extend xs D d) (levels d)=mouth (extend ys D k) (levels k)) :
    d=k ∧ xs=ys := by
  have g : size (extend xs D d).length (levels d)=size (extend ys D k).length (levels k) := by
    rw [batchSize _ _ _ h,batchSize _ _ _ a,l]
  have f : extend xs D d=extend ys D k ∧ levels d=levels k := by
    rcases u with r|r
    · exact distinct _ _ g r
    exact uniqueSite _ _ g r
  have e : d=k := by rw [←depthCount d,f.2,depthCount]
  refine ⟨e,?_⟩
  have z := f.1
  rw [e] at z
  exact List.append_cancel_right z

theorem descent (i : Nat) (e : i≤d) :
    let n := levels d
    let m := levels (d-i)
    let length := size (extend xs D d).length n
    let delay := 56*(n-m)+14*i
    state program (word xs D d true) (length+delay)=Ratio.stage (3*(m+1)) (m+1) := by
  induction i with
  | zero =>
    have q := (prelude (extend xs D d) (levels d) true).compose (Ratio.initial (levels d))
    dsimp only
    simp only [Nat.sub_zero,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact q.1
  | succ i ih =>
    have z := ih (by omega)
    dsimp only at z ⊢
    let m := levels (d-(i+1))
    have r : levels (d-i)=2*m+1 := by
      have := Nat.two_pow_pos (d-(i+1))
      unfold m levels
      rw [show d-i=d-(i+1)+1 by omega,Nat.pow_succ]
      omega
    have j : levels (d-i)≤levels d :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) _
    have b : 56*(levels d-levels (d-(i+1)))+14*(i+1)=
        56*(levels d-levels (d-i))+14*i+7*(2*(3*(m+1)+(m+1))+2) := by
      change 56*(levels d-m)+_=_
      omega
    rw [b,←Nat.add_assoc]
    rw [r,show 3*(2*m+1+1)=2*(3*(m+1)) by omega,
      show 2*m+1+1=2*(m+1) by omega] at z
    rw [r,state,Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.plus]
    rw [state] at z
    rw [z]
    exact (Ratio.halves (3*(m+1)) (m+1)).1

end Rule30.SparseTag.Tide
