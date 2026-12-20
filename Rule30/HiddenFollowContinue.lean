import Rule30.HiddenFollowStore
import Rule30.HiddenFollowChain

/-!
Continue the address computation on the same ordinary trajectory.
Its output at tick 91 is the initial address of an infinite chain.
The existing detector reports this first output only.
-/
namespace Rule30.HiddenFollow.Computed
open HiddenTile HiddenTile.Relay
open Running
open Ruler (frame)
open Register (detector)

theorem persistent (n : Nat) (q x y b c : Bool) :
    Persistent (source n q x y b c) := by
  intro j t
  let i := start n+109+26*(j-start n).toNat+2
  refine ⟨i,17*t+2,by unfold i;omega,by omega,?_⟩
  rw [tail _ _ _ _ _ _ _ _ (by unfold i;omega),lane,
    show ((i-(start n+109))%26).toNat=2 by unfold i;omega,
    clock,show (15+(17*t+2))%17=0 by omega]
  rfl

theorem continueRead {n : Nat} (m : 180≤n) (x y b c : Bool) :
    let z := source n true x y b c
    let j := start n
    ∃ chain : Chain z j 91,
      frame z (chain.read 0) j=select (x && y) b c ∧
      (∀ t, detector.fires (run z t) ↔ t=68*n+171 ∧ frame z (chain.read 0) j=true) := by
  intro z j
  obtain ⟨p⟩ := (persistent n true x y b c).chain j 91
  have a : frame z (p.read 0) j=select (x && y) b c := by
    have h := (p.step 0).actual.1
    rw [Int.natCast_zero,Int.sub_zero,p.first] at h
    rw [show frame z (p.read 0) j=frame z 91 j from h,frame]
    exact ((ready n true x y b c).1.history.2.2.2.2.2.2.2).trans (Bool.true_and _)
  refine ⟨p,a,fun t => ?_⟩
  rw [a,verdict m]
  simp

end Rule30.HiddenFollow.Computed
