import Rule30.CouplerArchiveAlarm

/-! A diagnostic reverses one cell of the generated sample.
An independent ordinary row realizes the intervention and agrees
with the original detector before that tick. -/
namespace Rule30.Coupler.Archive.Socket
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open QueueVeto.FuseLine (First pulse)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option Elab.async false

variable {x y z p : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c d e f : Bool}

def flip (x : Row) : Row := fun j=>if j= -1 then !x j else x j
def alternate (x : Row) (n : Nat) := repair x n (-1) (flip (run x n))

theorem changed (x : Row) (n : Nat) :
    run (alternate x n) n=flip (run x n) ∧
      ∀u≤n,∀j : Int,(-1:Int)-↑n+↑u<j → run (alternate x n) u j=run x u j := by
  apply Quick.Seven.Library.Steer.Back.restore
  intro j l
  rw [flip,if_neg (by omega)]

theorem alone (x : Row) (n : Nat) :
    run (alternate x n) n (-1)=(!run x n (-1)) ∧
    ∀j : Int,j≠ -1 → run (alternate x n) n j=run x n j := by
  rw [(changed x n).1]
  exact ⟨if_pos rfl,fun _ l=>if_neg l⟩

theorem faceFlip (x : Row) : flip (face x)=face (flip x) := by
  funext j
  by_cases e : j= -1
  · rw [e];rfl
  rw [flip,if_neg e,face,face,flip,if_neg e]

def testTime (n t : Nat) := span n+t

theorem altered (h : Shared z (frame x n) t) :
    Dock (alternate (warm x (reader z t) n) (testTime n t)) (total n t)
      (!TraceAt x n (-1) t) := by
  have e : total n t=testTime n t+52 := by unfold total testTime;omega
  have u := ship (flip (run (frame x n) t))
  rw [Dock,show flip (run (frame x n) t) (-1)=(!TraceAt x n (-1) t) from rfl] at u
  rw [Dock,e,run_add,(changed ..).1,testTime,run_add,(started ..).1,opens h,faceFlip]
  exact u

def diagnostic (x : Row) (n : Nat) (i : Int) (t : Nat) :=
  if t<n then run x t i else run (flip (run x n)) (t-n) i

theorem trace (h : Shared z (frame x n) t) (g : Safe i (total n t)) (u : Nat) :
    let y := warm x (reader z t) n
    diagnostic y (testTime n t) i u=run (alternate y (testTime n t)) u i := by
  dsimp only [diagnostic]
  split
  · rename_i m
    have d : u≤total n t+4 := by unfold total testTime at *;omega
    rw [leading (measured h) g d,leading (altered h) g d]
  rename_i m
  rw [←(changed ..).1,←run_add,show testTime n t+(u-testTime n t)=u by omega]

def reports (v : Nat → Bool) :=
  ∃t : Nat,2≤t ∧ v (t-2)=false ∧ v (t-1)=true ∧ v t=false

theorem reversed (h : Shared z (frame x n) t) (g : Safe i (total n t)) :
    reports (diagnostic (warm x (reader z t) n) (testTime n t) i) ↔
      ¬alarm (board x z n t i) := by
  let y := alternate (warm x (reader z t) n) (testTime n t)
  have e : reports (diagnostic (warm x (reader z t) n) (testTime n t) i) ↔
      alarm (view y i) := by
    unfold reports alarm
    apply exists_congr
    intro u
    rw [Vault.listener,pulse,trace h g,trace h g,trace h g]
  rw [e,heard h g,outcome (altered h) g]
  cases TraceAt x n (-1) t <;> decide

end Rule30.Coupler.Archive.Socket
