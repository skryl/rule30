import Rule30.QueueVetoFuseTrackReverseCycle

/-! The precursor travels west at 26 cells per three ticks up
to a bounded offset. It retreats at least one site on each tick. -/
namespace Rule30.QueueVeto.FuseTrack.Reverse
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short invert invert_ok)
set_option maxRecDepth 8192
set_option Elab.async false

def credit (i : Id) := [46,23,0,28,32,21,28,8,0,28,32,21,46,41,54,43,32,21,28,8,0,28,32].getD i.val 0

theorem balance : ∀ i : Id,3*(panel i).d+credit i≥26+credit (next i) := by
  decide +kernel

variable {x : Row} {r s p : Int} {i : Id} {t : Nat}

theorem history (h : Fits (run x t) r (panel i)) :
    ∃ j : Id,∃ a,Fits x a (panel j) ∧ a+↑t≤r ∧
      26*↑t+↑(credit j)≤3*(r-a)+↑(credit i) := by
  induction t generalizing r i with
  | zero => exact ⟨i,r,h,by omega,by omega⟩
  | succ t ih =>
    have u := h.previous (checked i).2
    obtain ⟨j,a,f,v,g⟩ := ih u
    have l := (checked i).2.1
    have z := balance i
    exact ⟨j,a,f,by omega,by omega⟩

theorem limit (h : Fits (run x t) r (panel i)) (g : Base x s p) :
    s+↑t≤r+4 ∧ 26*↑t≤3*(r-s)+12+↑(credit i) := by
  obtain ⟨j,a,f,u,v⟩ := history h
  have z := f.limit g (checked j).1
  omega

end Rule30.QueueVeto.FuseTrack.Reverse
