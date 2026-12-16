import Rule30.CopperOboeGate

/-! One input order reaches the distinguished halt. The swapped input bypasses it and executes every step of the arbitrary supplied two-counter computation. -/
namespace Rule30.Copper.Oboe
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

private theorem combine {α : Type} (f : α → α) (s : α) (k i : Nat) :
    iterateSource f s (k+i)=iterateSource f (iterateSource f s k) i := by
  induction k generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add,iterateSource,ih];rfl

private theorem skipped (p : Entry) (x r j : Nat) :
    (iterateSource (Two.step (gate p).code) ((gate p).start (r+(x+1)) r) j).pc.val≠2 := by
  induction r generalizing j with
  | zero =>
    rw [Nat.zero_add]
    cases j with
    | zero => exact (by decide : (0:Nat)≠2)
    | succ j =>
      cases j with
      | zero => exact (by decide : (1:Nat)≠2)
      | succ j =>
        have e := forward p x 0 j
        rw [Nat.zero_add,show 2*0+2+j=j+2 by omega] at e
        rw [e]
        change _+1+1+1≠2
        omega
  | succ r ih =>
    rw [Nat.succ_add]
    cases j with
    | zero => exact (by decide : (0:Nat)≠2)
    | succ j =>
      cases j with
      | zero => exact (by decide : (1:Nat)≠2)
      | succ j => exact ih j

structure Job where
  target : Entry
  x : Nat
  y : Nat
  r : Nat

namespace Job
variable (z : Job)

def built := gate (boot z.target z.y)
def big := z.r+(z.x+1)
def start (v : Bool) := z.built.start (Verse.left z.r z.big v) (Verse.right z.r z.big v)
def runAt (v : Bool) := iterateSource (Two.step z.built.code) (z.start v)
def stop (v : Bool) := runs z.built.code (z.start v)
def reached (v : Bool) := ∃j,(z.runAt v j).pc.val=2
def targetStop := runs z.target.code (z.target.start z.x z.y)

theorem order : z.r<z.big := by unfold big;omega

theorem reaches : (z.runAt true (2*z.r+1)).pc.val=2 := by
  let p := boot z.target z.y
  exact congrArg (fun s => s.pc.val) (strip p 0 (z.x+1) z.r 1)

theorem flag (v : Bool) : z.reached v ↔ v=true := by
  cases v
  · constructor
    · rintro ⟨j,e⟩
      exact False.elim (skipped (boot z.target z.y) z.x z.r j e)
    · intro e;contradiction
  exact ⟨fun _ => rfl,fun _ => ⟨_,z.reaches⟩⟩

theorem outcome (v : Bool) : z.stop v ↔ v=true ∨ z.targetStop := by
  cases v
  · rw [or_iff_right (by decide : false≠true)]
    exact (resumed (boot z.target z.y) z.x z.r).trans
      ((boots z.target z.y z.x 0).trans (by rw [Nat.zero_add];rfl))
  exact ⟨fun _ => Or.inl rfl,fun _ => ⟨_,stopped (boot z.target z.y) (z.x+1) z.r⟩⟩

theorem trajectoryAt (j : Nat) :
    z.runAt false (2*z.r+2+(z.y+j))=
      lift jump (lift (embed z.target z.y)
        (iterateSource (Two.step z.target.code) (z.target.start z.x z.y) j)) := by
  refine (forward (boot z.target z.y) z.x z.r (z.y+j)).trans ?_
  rw [combine _ _ z.y j,enters,Nat.zero_add,trajectory (translates z.target z.y)]

end Job

end Rule30.Copper.Oboe
