import Rule30.TrackSpoolFiveThirdRead

/-! The fourth dependent sweep. All cold positions have now been
consumed. On every input containing a cold position, a live group
writes exactly its indicated number of zeros. The all-live input
instead doubles its pairs and keeps the high phase. -/
namespace Rule30.TrackSpool.Five.Fourth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def weight (n : Nat) (p q : Bool) : Count → Nat
  | .zero => if p then (if q then n*8 else n*2) else n/2
  | .one | .three => n/8
  | .two => if !p && q then n*2 else n/2
  | .four => if p then n*2 else n/2

def branch (n : Nat) (p q f : Bool) (u : Count) (b : Bool) : Word :=
  if b then if f then letters (n*16) else Choice.zeros (weight n p q u)
  else []

def line (n : Nat) (bs : Word) :=
  let v := Count.zero.finish bs
  emit (branch n v.p v.second v.clear) .zero bs

variable {n d : Nat} {bs : Word}

theorem low (l : n%8=0) (p q : Bool) (u : Count) (b : Bool) :
    machine.walk false false (Third.branch n p q u b)=(false,branch n p q false u b) := by
  have e (m : Nat) (h : m%2=0) :
      machine.walk false false (Choice.zeros m)=(false,Choice.zeros (m/2)) := by
    have w := Second.zeroWalk (m/2) false false
    rw [show m/2*2=m by omega] at w
    exact w
  cases u <;> cases b <;> cases p <;> cases q <;>
    simp [Third.branch,Third.low,output,branch,weight] <;>
    first | rfl | exact Lanes.plain _ | exact e _ (by omega) |
      (rw [e _ (by omega)];congr 2;omega)

theorem high (n : Nat) (h : bs.count false=0) :
    machine.walk true true (emit (Third.branch n true true) .zero bs)=
      (true,emit (branch n true true true) .zero bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp at h
    simp at h
    rw [emit,Weave.Machine.append]
    change (let t := machine.walk true true (letters (n*8))
            let w := machine.walk true t.1 (emit (Third.branch n true true) .zero bs)
            (w.1,t.2++w.2))=_
    rw [active]
    dsimp only
    rw [ih h,show n*8*2=n*16 by omega];rfl

theorem walk (l : n%8=0) (h : Count.fits .zero bs) :
    let v := Count.zero.finish bs
    machine.turn (v.clear,Third.line n bs)=(v.clear,line n bs) := by
  let v := Count.zero.finish bs
  change machine.walk v.clear v.clear (emit (Third.branch n v.p v.second) .zero bs)=
    (v.clear,emit (branch n v.p v.second v.clear) .zero bs)
  cases e : v.clear
  · exact visit h false (fun _ => false) (fun u b _ => low l v.p v.second u b)
  have a : v=.zero := by revert e;cases v <;> decide
  have w := Count.amount h
  change v.val=0+bs.count false at w
  rw [a] at w ⊢
  exact high n (by simpa [Count.val] using w.symm)

theorem epoch (l : 0<d) (h : Count.fits .zero bs) :
    Code.epoch (Depth.source d bs) (2*d+10)=Weave.start table
      ((Count.zero.finish bs).clear,line (Depth.maximum d) bs) := by
  rw [show 2*d+10=2*d+8+1+1 by omega,Code.epoch,Code.epoch,Third.epoch l h,
    Weave.first,Weave.second]
  change Weave.start _ (Weave.turn machine.compile _)=_
  rw [Weave.Machine.exactly,walk (eight l) h]

end Rule30.TrackSpool.Five.Fourth
