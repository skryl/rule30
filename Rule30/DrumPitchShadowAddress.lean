import Rule30.DrumPitchShadowTrial
import Rule30.PentaPitchAddress

/-! The route can choose the exact affine destination of a Pitch sample. A single live path works at arbitrary depth with a fixed computable script. Finite paths admit an ultimately periodic continuation. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def depth (R : Nat) := 4*R-3

theorem width (R : Nat) (h : 2≤R) : blocks (depth R)=Pitch.width R := by
  unfold blocks depth Pitch.width
  omega

def source (R : Nat) (w : Delay) (j i : Nat) := Pitch.issued R (index w j) i
def desired (R N : Nat) (w : Delay) (j i : Nat) :=
  index w (j+1)=source R w j i+N

theorem selected {R : Nat} (h : 2≤R) (w : Delay) (j i : Nat) (r : Bool)
    (l : i<15*R) (e : i%5=Pitch.column r) :
    i/5≤depth R ∧ issueAt (depth R) w j (i/5) r=source R w j i := by
  rw [issueAt,source,Pitch.issued,beginAt,width R h,show col r=Pitch.column r by rfl]
  unfold depth
  constructor
  · omega
  congr 1
  omega

theorem exactDate {R : Nat} (h : 2≤R) {N : Nat} {w : Delay} {j i : Nat}
    (a : desired R N w j i) :
    beginAt (depth R) w (j+1)=Pitch.receive R N (source R w j i) := by
  rw [beginAt,width R h,a,Pitch.receive]

def path (R N : Nat) (atBlock : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Pitch.issued R (path R N atBlock j) (atBlock j)+N

def affine (R N : Nat) (atBlock : Nat → Nat) : Delay := fun j =>
  path R N atBlock (j+1)-path R N atBlock j-2

def cutoff (w : Delay) (m : Nat) : Delay := fun j => if j<m then w j else 0

theorem follows {R N : Nat} (h : 2≤R) (atBlock : Nat → Nat)
    (v : ∀k,2≤atBlock k+N) (j : Nat) :
    desired R N (affine R N atBlock) j (atBlock j) := by
  have a (k : Nat) : index (affine R N atBlock) k=path R N atBlock k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [index,ih,affine]
      have z := Nat.le_mul_of_pos_left (path R N atBlock k)
        (show 0<Pitch.width R by unfold Pitch.width;omega)
      rw [path,Pitch.issued]
      have := v k
      omega
  rw [desired,a,source,a,path]

theorem truncate {w : Delay} {j m : Nat} {R N i : Nat} (h : desired R N w j i) (l : j<m) :
    desired R N (cutoff w m) j i := by
  have a (k : Nat) (v : k≤m) : index (cutoff w m) k=index w k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [index,index,ih (by omega),cutoff,if_pos (by omega)]
  rw [desired,a (j+1) l,source,a j (by omega)]
  exact h

theorem finiteStock (p : Policy) (w : Delay) (m n : Nat) (q b : Bool) (tail : Row) :
    Rotor.Front.Pulse.eventuallyRepeats
      (row (fun j => if j<m then p j else (false,false)) (cutoff w m) n q b tail) := by
  apply periodic _ _ _ _ _ _ m 1 (by decide)
  intro j h
  simp [cutoff,show ¬j<m by omega,show ¬j+1<m by omega]

end Rule30.DrumPitch.Carry.Shadow
