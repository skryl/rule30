import Rule30.TrackSpoolQuotientFieldChainUse

/-!
Limit of these particular clocks. The long delays restore the pulse
at every observed address. The unedited stream of low inputs, high
operands and results is periodic with period dividing 2388.
-/
namespace Rule30.TrackSpool.Quotient.Field.Chain
open LampStop.Octave (Op)
open Ruler (frame)
open Window

variable {i t n : Nat} {s : Schedule} {u : Path}

theorem participates (w : (build s t u n).c.testBit i=true) :
    ∃k,k<n ∧ (active s (t+k)).testBit i=true := by
  induction n generalizing u t with
  | zero => simp [build] at w
  | succ n ih =>
    by_cases e : (active s t).testBit i=true
    · exact ⟨0,by omega,by simpa⟩
    rw [build,prepend,Nat.testBit_xor,Nat.testBit_and,
      Bool.eq_false_iff.mpr e,Bool.false_and,Bool.xor_false] at w
    obtain ⟨k,l,p⟩ := ih w
    exact ⟨k+1,by omega,by rwa [show t+(k+1)=t+1+k by omega]⟩

theorem fits (l : i<2388) (w : (build s t u n).valid.testBit i=true)
    (k : Nat) (d : k<n) (e : (active s (t+k)).testBit i=true) :
    i+2<(u.after k).width := by
  induction n generalizing t k u with
  | zero => omega
  | succ n ih =>
    rw [build] at w
    obtain ⟨p,q⟩ := valid l w
    cases k with
    | zero => exact q e
    | succ k =>
      rw [show t+(k+1)=t+1+k by omega] at e
      exact ih p _ (by omega) e

theorem strict (l : i<2388) : start slots i<Window.stop slots i := by
  have w : (build slots 0 (lane true) 1780).c.testBit i=true := by
    rw [(writes true).2.1,if_pos rfl,Plan.Packed.ones_bit,decide_eq_true l]
  obtain ⟨k,p,e⟩ := participates w
  rw [Nat.zero_add,on l p] at e
  omega

theorem visible (l : i<2388) (b : Bool) :
    i<(atTick b (start slots i)).width := by
  have w : (build slots 0 (lane b) 1780).valid.testBit i=true := by
    rw [(writes b).2.2,Plan.Packed.ones_bit,decide_eq_true l]
  have a := strict l
  have e : start slots i<1780 := by unfold Window.stop at a;omega
  have g := fits l w _ e (by rw [Nat.zero_add,on l e];exact ⟨Nat.le_refl _,a⟩)
  unfold atTick
  omega

def pattern (b : Bool) (i : Nat) :=
  (atTick b (start slots i)).word.testBit i

theorem shape (q : Fin 8) (v : List Op) (d : Nat) :
    low (board q v) v.length d=pattern (bit q v) (index d) := by
  let n := v.length
  let a := start slots (index d)
  have d' := strict (inside d)
  have k : a≤1780 := by unfold a;unfold Window.stop at d';omega
  have z := see (train q v (d/2388)) a (index d) k (visible (inside d) (bit q v))
  have y := local_cell (board q v) n d (fun _ => 8+a) 0
  simp only [Int.add_zero,stage,←Ruler.add,wait] at y
  rw [low,enter,agree (source q v).1 _ _ (by omega),←Ruler.add,base,Nat.add_assoc,Nat.add_assoc]
  exact y.trans z

theorem repeats (q : Fin 8) (v : List Op) (d : Nat) :
    let x := board q v
    let n := v.length
    low x n (d+2388)=low x n d ∧
    data x n (d+2388)=data x n d ∧
    out x n (d+2388)=out x n d := by
  let x := board q v
  let n := v.length
  have h := source q v
  have e (k : Nat) : low x n (k+2388)=low x n k := by
    rw [show x=board q v by rfl,show n=v.length by rfl,shape,shape,
      show index (k+2388)=index k by unfold index;omega]
  have r : out x n (d+2388)=out x n d := by
    rw [←(forward h _).1,←(forward h d).1,show d+2388+1=d+1+2388 by omega,e]
  refine ⟨e _,?_,r⟩
  rw [operation h,operation h,e] at r
  exact Bool.xor_left_inj.mp r

end Rule30.TrackSpool.Quotient.Field.Chain
