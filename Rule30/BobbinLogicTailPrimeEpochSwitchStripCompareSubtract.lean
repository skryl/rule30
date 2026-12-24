import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareTransfer

/-! Simultaneously decrement both unary counts while they are nonzero.
Each return is exact from the moving signal onward. The old western
cells need no erasure, since this suffix includes the entire future
readout cone. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare

def agrees (x y : Row) (i : Int) := ∀j : Int,i≤j → x j=y j

theorem cone {x y : Row} {i : Int} (g : agrees x y i) (t : Nat) :
    agrees (Rule30.run x t) (Rule30.run y t) (i+↑t) := by
  induction t with
  | zero => simpa [Rule30.run] using g
  | succ t ih =>
    intro j l
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih (j-1) (by omega),
      ih j (by omega),ih (j+1) (by omega)]

private theorem shared {x y : Row} {i : Int} {v : Word} (g : channel x i v)
    (h : channel y i v) : agrees x y i := by
  intro j l
  rw [show j=i+↑(j-i).toNat by omega,g,h]

private theorem installed (a b : Nat) (s d : Bool) (v : Word) :
    channel (input a b s d v) (-48*↑a)
      (signal s (line (distance a b) (register true d++v))) := by
  have g := approaching a b s d v 0 (Nat.zero_le _)
  simpa only [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.mul_zero,
    Int.add_zero,Nat.sub_zero,result,store] using g

theorem cancel (a b m : Nat) (s d : Bool) (v : Word) (l : m≤a) (r : m≤b) :
    agrees (Rule30.run (input a b s d v) (48*m))
      (input (a-m) (b-m) s d (store true d v (6*m))) (-48*↑(a-m:Nat)) := by
  have g := approaching a b s d v (6*m) (by unfold distance;omega)
  have e := even m m d
  rw [show visit m m=6*m by unfold visit;omega] at e
  rw [show 8*(6*m)=48*m by omega,show (-48:Int)*↑a+8*↑(6*m:Nat)= -48*↑(a-m:Nat) by omega,
    show distance a b-6*m=distance (a-m) (b-m) by unfold distance;omega,e] at g
  exact shared g (installed _ _ _ _ _)

theorem residual (a b : Nat) (s d : Bool) (v : Word) :
    let m := min a b
    let z := store true d v (6*m)
    let x := input a b s d v
    let y := input (a-b) (b-a) s d z
    (∀t : Nat,agrees (Rule30.run x (48*m+t)) (Rule30.run y t) (-48*↑(a-b:Nat)+↑t)) ∧
      z.length=v.length+72*m ∧ ∀w,store true d w (6*m)=z → w=v := by
  dsimp only
  have g := cancel a b (min a b) s d v (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  rw [show a-min a b=a-b by omega,show b-min a b=b-a by omega] at g
  refine ⟨?_,?_,fun w h => retains _ _ _ _ _ h⟩
  · intro t
    rw [run_add]
    exact cone g t
  rw [space]
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare
