import Rule30.ForwardLoomRunnelEdit

/-! Identify a literal generated entry with the transition removed
by the single-cell intervention. The layer is a parameter, so
the same unedited orbit supports every test below the public depth. -/
namespace Rule30.ForwardLoom.Runnel
open Bobbin.Fifo.Depth (tree)
open HiddenTile.Holly.Home.Nine (detector)

variable {d i r : Nat}

theorem entry (i : Nat) (h : r<d) :
    (sourceAt (i+d) (i+d) r).ones[4]?=some 3 := by
  rw [sourceLayer (show d=(d-r)+r by omega),Bobbin.Fifo.Depth.pair]
  obtain ⟨s,e⟩ : ∃s,i+(d-r)=s+1 := ⟨i+(d-r)-1,by omega⟩
  obtain ⟨w,f⟩ := Plait.first s
  rw [e,tree,f]
  rfl

def digitAt (a b : Bool) : Bobbin.Fifo.Digit := if a ^^ b then 3 else 0

theorem deep (i : Nat) (h : r<d) :
    let x := board d i i
    let u := previous r
    let v := editTime r
    let w := sourceAt (i+d) (i+d) r
    w.ones[4]?=some 3 ∧
    w.ones[4]?=some (digitAt (run x u 7) (run x v 7)) ∧
    digitAt (changed x r u 7) (changed x r v 7)=0 ∧
    (∀j,j≠7 → changed x r v j=run x v j) ∧
    Retry.First x (duration d (tree i).length+952) ∧
    ∀t,¬foundEdit x r t ∧ ¬detector.fires (changed x r t) := by
  dsimp only
  have g := installed d i i
  have l : 0<(tree i).length := List.length_pos_iff.mpr (Bobbin.Fifo.Depth.large i)
  obtain ⟨a,b,c,e,f⟩ := g.lost h l
  rw [entry i h,a,b,c,e]
  exact ⟨rfl,rfl,rfl,f,g.original,g.veto h l⟩

end Rule30.ForwardLoom.Runnel
