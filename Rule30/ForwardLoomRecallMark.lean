import Rule30.ForwardLoomRecallCheck

/-! A local installation, physical write, continuation and
eventual alarm on one ordinary Rule 30 execution. -/
namespace Rule30.ForwardLoom.Recall
open Seam

variable {a d k r : Nat}

theorem codeRow (a d k r : Nat) (b : Bool) :
    (code (data a d true) (data a d false) k r).row (data a d b)=board a d k r b :=
  installed _ _ _ _ _

theorem site (a d k r : Nat) (b : Bool) :
    let X := run (board a d k r b) (send a)
    X 0=b ∧ X 1=false ∧ X 2=true ∧
      Seam.optional X=issued (after (target a d b) (8*a+4)) ∧
      run X 1 1=(!b) := by
  have h := arrives (reached a) (false::zeros d) (pre (wait k) (checkRail a d k r)) b
  dsimp only at h
  rw [readTime,timing,show 20*(2*a+1)+4=send a by unfold send;omega,
    show 4*(2*a+1)=8*a+4 by omega] at h
  cases b <;> exact h

theorem issue (a d k r : Nat) (b : Bool) :
    let X := run (board a d k r b) (emit a)
    result X=issued (after (target a d b) (enter a d+1)) ∧
    result X=(if b then loop else []) ∧ (returned X=loop ↔ b=true) := by
  have h := produced (reached a) b false (zeros d) (pre (wait k) (checkRail a d k r))
  dsimp only at h
  rw [show earlierBits a++b::false::zeros d=data a d b from rfl,
    counts,timing,show 20*(2*a+1)+20=emit a by unfold emit;omega,
    show 4*groups a d+2*(2*a+1+0)=enter a d by unfold enter;omega] at h
  exact h

theorem edit (a d k r : Nat) (b : Bool) :
    changeOne (run (board a d k r b) (send a+1))=
      run (board a d k r (!b)) (send a+1) := by
  have h := switch (reached a) b (false::zeros d) (pre (wait k) (checkRail a d k r))
  rw [readTime,timing,show 20*(2*a+1)+4=send a by unfold send;omega] at h
  exact h

theorem event (e : test a d k r=true) :
    ¬doubleLow (board a d k r true) ∧ firstGap (board a d k r false) (date a d k r) := by
  have z := compare (full a d true) (full a d false) (k:=k) (r:=r) (checked e)
  rw [release,counts] at z
  exact z

theorem exact (e : test a d k r=true) (b : Bool) :
    Halts CTS.next CTS.halted (target a d b) ↔ doubleLow (board a d k r b) := by
  rw [tag]
  cases b
  · exact ⟨fun _ => ⟨_,(event e).2.1⟩,fun _ => rfl⟩
  exact ⟨by simp,fun z => False.elim ((event e).1 z)⟩

end Rule30.ForwardLoom.Recall
