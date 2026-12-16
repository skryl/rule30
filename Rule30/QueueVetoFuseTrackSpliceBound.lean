import Rule30.QueueVetoFuseTrackSpliceEntry

/-! An arbitrary physical duration. At a junction between two
synchronized Flare phases, the rightmost flipped bit forces a
rapidly moving western disagreement in every initial preimage. -/
namespace Rule30.QueueVeto.FuseTrack.Splice
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

variable {x : Row} {r s p q a : Int} {i t : Nat}

theorem walk (v : i<4800) (h : Fits (run x t) r (tile i)) :
    ∃ j u,j<4800 ∧ Fits x u (tile j) ∧
      26*↑t+↑(tile j).credit≤3*(r-u)+↑(tile i).credit := by
  induction t generalizing r i with
  | zero => exact ⟨i,r,v,h,by omega⟩
  | succ t ih =>
    obtain ⟨l,g⟩ := closed i v
    obtain ⟨j,u,f,h,w⟩ := ih l (h.previous g)
    have e := g.2.2.2.2.2.1
    exact ⟨j,u,f,h,by omega⟩

theorem bound (f : Base x a s) (h : Join (run x t) r p q) (u : p%13=q%13) :
    26*↑t≤3*(r-a)+359 := by
  obtain ⟨i,d,l,v,g⟩ := start h u
  obtain ⟨j,b,k,w,e⟩ := walk l g
  have z := w.incompatible (closed j k).2 f
  omega

theorem moving (f : Base x a s) (h : Join (run x t) (r+↑t) p q) (u : p%13=q%13) :
    23*↑t≤3*(r-a)+359 := by
  have z := bound f h u
  omega

end Rule30.QueueVeto.FuseTrack.Splice
