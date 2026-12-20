import Rule30.BobbinRelayRailTwentyThree
import Rule30.BobbinRelayRailTwinBoundary
import Rule30.BobbinRelayRailTwinLiveBoot
import Rule30.BobbinRelayRailTwinStagePack

/-!
Rephase the output clock by 40 forward ticks. The first 17 trits
compensate for the rotation and the other 23 give one new pulse.
The eastern history and the internal bit can both be arbitrary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.Supply
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

def lead := u.take 17
def fresh := u ++ lead
def packet (b : Bool) (s : Tape) :=
  Rec.concat (plate b) width (Repeat.unscan fresh s)
def strip (f : Nat → Bool) : Nat → Tape → Tape
  | 0,s => s
  | k+1,s => packet (f k) (strip f k s)

variable {x s : Tape} {n k : Nat} {b : Bool}

theorem emit (w : Window x n width (plate b)) :
    trace (steps x 40) (n+width) 40=fresh := by
  rw [Twin.Boundary.output w (by decide)]
  have h : Window (plate b) 0 (240+2) (word b).testBit := by
    intro i _
    rw [Nat.zero_add]; rfl
  have t : Twin.Live.fits 240 (word b) fresh.reverse=true := by cases b <;> decide +kernel
  have z := Twin.Live.fits_ok h t
  rw [Twin.Future,List.reverse_reverse,List.length_reverse] at z
  exact z

theorem rotate (k : Nat) : lead ++ train v [] k=train u [] k ++ lead := by
  induction k with
  | zero => simp [train,Twin.train]
  | succ k ih =>
    change lead ++ (v ++ train v [] k)=(u ++ train u [] k) ++ lead
    rw [←List.append_assoc,show lead ++ v=u ++ lead by rfl,
      List.append_assoc,ih,List.append_assoc]

theorem step (h : At x n (train u [] k)) (d : drop x n=packet b s) :
    At (steps x 40) (n+width) (train u [] (k+1)) ∧
    drop (steps x 40) (n+width)=s := by
  obtain ⟨w,r⟩ := Twin.Stage.unpack (w:=plate b) (l:=width) (s:=Repeat.unscan fresh s) d
  have e := emit w
  have a := (TwentyThree.cross h w).1
  have h₀ : At (steps x 40) (n+width) fresh := e
  have y : At (steps x 40) (n+width) (fresh ++ train v [] k) :=
    h₀.extend (by rw [show fresh.length=40 by rfl,reverse_cancel];exact a)
  rw [fresh,List.append_assoc,rotate,←List.append_assoc] at y
  exact ⟨(At.take y).1,by rw [Repeat.before,e,r,Repeat.packed]⟩

theorem build (f : Nat → Bool) (m : Nat) (h : At x n (train u [] k))
    (d : drop x n=strip f m s) :
    At (steps x (40*m)) (n+width*m) (train u [] (k+m)) ∧
    drop (steps x (40*m)) (n+width*m)=s := by
  induction m generalizing x n k with
  | zero => exact ⟨h,d⟩
  | succ m ih =>
    rw [strip] at d
    obtain ⟨u₀,g⟩ := step h d
    have z := ih u₀ g
    rw [show 40*(m+1)=40+40*m by omega,steps_add,
      show n+width*(m+1)=n+width+width*m by rw [Nat.mul_succ];omega,
      show k+(m+1)=k+1+m by omega]
    exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.Supply
