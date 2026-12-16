import Rule30.CyclicScanClipWord

/-! Each physical visit accounts for three actual cyclic-tag commands, including the intervening regenerated idle blocks and the transition back to the first live block. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

theorem rotates (m : Nat) (z : Bits) {i : Nat} (l : i<span m) :
    rest m z i ++ block (decide (i<2)) (!z.1) =
      queue m (rotate (decide (i<2)) z) ((i+1)%span m) := by
  unfold span at l
  match i with
  | 0 =>
    rw [Nat.mod_eq_of_lt (show 0+1<span m by unfold span;omega)]
    simp [rotate,rest,queue,block,List.append_assoc]
  | 1 =>
    cases m with
    | zero => simp [span,rotate,rest,queue,block,gap,List.append_assoc]
    | succ m =>
      rw [Nat.mod_eq_of_lt (show 1+1<span (m+1) by unfold span;omega),
        spacer _ _ 0 (by omega)]
      simp [rotate,rest,block,gap,List.append_assoc]
  | i+2 =>
    have c : rotate (decide (i+2<2)) z=z := by rw [rotate,if_neg (by simp)]
    rw [c,rest,block,if_neg (by simp),List.append_assoc,shift]
    by_cases h : i+1=m
    · subst m
      rw [show i+2+1=span (i+1) by unfold span;omega,Nat.mod_self,show i+1-i-1=0 by omega]
      simp [queue,rest,block,gap,List.append_assoc]
    rw [Nat.mod_eq_of_lt (show i+2+1<span m by unfold span;omega),
      show i+2+1=i+1+2 by omega,spacer _ _ (i+1) (by omega),
      show m-i-1=m-(i+1) by omega]

theorem evolution (m : Nat) (z : Bits) (j : Nat) :
    current m z (3*j)=beginTape (queue m (state m z j) (j%span m)) := by
  induction j with
  | zero =>
    rw [first,queueZero]
    rfl
  | succ j ih =>
    rw [current,Nat.mul_succ,joinSteps,←current,ih,queue,triple,rotates _ _ (Nat.mod_lt _ (positive m)),
      following,active,Nat.mod_add_mod]

end Rule30.CyclicScan.Clip
