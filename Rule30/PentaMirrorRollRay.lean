import Rule30.PentaMirrorRollWord

/-! One fixed, independently unmodified row. Changing just two
initial cells turns its unique moving trigger on or off. -/
namespace Rule30.Penta.Mirror.Roll
set_option Elab.async false
set_option maxRecDepth 4096


open HiddenTile

def labels (b : Bool) (i : Int) := b && decide (i=0)
def seed (b : Bool) : Row := fun i => braid (labels b) 0 (i-1)

theorem aligned (b : Bool) (t : Nat) (i : Int) :
    run (seed b) t i=braid (labels b) t (i-1-t) := by
  unfold seed
  rw [Recurrent.translate,←idle (labels b) t,Ruler.frame]
  congr 1;omega

theorem read (b : Bool) (t : Nat) (i : Int) :
    lit (run (seed b) t) i=true ↔ b=true ∧ i=t := by
  have h : Center.Reverse.word (run (seed b) t) i 27=
      Center.Reverse.word (braid (labels b) t) (i-1-t) 27 := by
    have e (n : Nat) (j : Int) : Center.Reverse.word (run (seed b) t) j n=
        Center.Reverse.word (braid (labels b) t) (j-1-t) n := by
      induction n generalizing j with
      | zero => rfl
      | succ n ih =>
        rw [Center.Reverse.word,Center.Reverse.word,aligned,ih,
          show j+1-1-(t:Int)=j-1-t+1 by omega]
    exact e _ _
  rw [lit,h,←lit,mark]
  cases b <;> simp [labels] <;> omega

theorem edit (i : Int) : seed true i≠seed false i ↔ i=25 ∨ i=26 := by
  by_cases b : (i-1)/26=0
  · have e : ∀j : Fin 26, (tile true).testBit j.val ≠ (tile false).testBit j.val ↔
        j.val=24 ∨ j.val=25 := by decide +kernel
    simp only [seed,braid,lane,labels,b,decide_true,Bool.and_true]
    change (tile true).testBit ((i-1)%26).toNat≠
        (tile false).testBit ((i-1)%26).toNat ↔ _
    rw [e ⟨((i-1)%26).toNat,by omega⟩]
    dsimp;omega
  simp [seed,braid,labels,b]
  omega

theorem exterior (b : Bool) (i : Int) (g : i<25 ∨ 26<i) :
    seed b i=lane false 0 (i-1) := by
  have e : seed true i=seed false i :=
    Classical.byContradiction fun h => (by have := (edit i).mp h;omega)
  cases b
  · rfl
  rw [e];rfl

end Rule30.Penta.Mirror.Roll
