import Rule30.TrackLyricPath
import Rule30.TrackLyricBarrier

/-! The fixed eight-rule Queue encoding cannot announce CM2
termination with a fixed local stencil rooted on these paths.
Opposite answers already occur in one three-instruction program
with one shared y and a one-unit difference in x. -/
namespace Rule30.TrackLyric.Epoch
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open Track.Latch.Fixed (program)
open HiddenTile.Ivy.Fifo (Word)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1100

def cm (p : Two.CM.Table) (s : Two.CM.State) :=
  (Queue.code program).row (Sender.input p s)

theorem stemBound (m : Nat) : m≤(Weave.input (Half.stem (2^m))).length := by
  have pos : 1≤Half.base := by
    rw [Half.base,Half.stride,Sender.magnitude]
    omega
  have a := Nat.lt_two_pow_self (n:=m)
  have b := Nat.mul_le_mul_left (2^m+1) pos
  rw [Weave.length,Half.span]
  omega

theorem twins (m : Nat) :
    ∃z : Word,m≤z.length ∧ z <+: Sender.input Two.CM.example3 ⟨0,1,m⟩ ∧
      z <+: Sender.input Two.CM.example3 ⟨0,0,m⟩ := by
  refine ⟨_,stemBound m,Half.larger _ _ _ ?_,Half.loop m⟩
  have := Half.large Two.CM.example3 1 m
  omega

variable {g : Nat → Int}

theorem indistinct (h : slow g) (w : Nat) :
    ∃y : Nat,∀test,sees g w test (cm Two.CM.example3 ⟨0,1,y⟩) ↔
      sees g w test (cm Two.CM.example3 ⟨0,0,y⟩) := by
  obtain ⟨m,b⟩ := finite program h w
  obtain ⟨z,l,a,c⟩ := twins m
  exact ⟨m,b z _ _ l a c⟩

theorem noCM (h : slow g) (w : Nat) (test : Nat → (Nat → Nat → Bool) → Prop) :
    ¬∀p s,Two.CM.Terminates p s ↔ sees g w test (cm p s) := by
  intro r
  obtain ⟨y,e⟩ := indistinct h w
  have b := e test
  rw [←r,←r,Two.CM.example3_result,Two.CM.example3_result] at b
  omega

/-- Any finite temporal and spatial stencil relative to the current
position is a function of this rectangle. Infinite width to the east
is allowed. Remaining stationary for the whole clip is allowed. -/
def look (g : Nat → Int) (w height : Nat) (x : Row) (t : Nat)
    (d : Fin height) (i : Nat) := run x (t+d.val) (path g t-w+i)

def crop (height : Nat) (s : Nat → Nat → Bool) (d : Fin height) (i : Nat) :=
  s d (height-d.val+i)

theorem cropped (w height : Nat) (x : Row) (t : Nat) :
    crop height (scene g (w+height) x t)=look g w height x t := by
  funext d i
  rw [crop,look,scene]
  congr 1
  omega

theorem fixed (h : slow g) (w height : Nat) (test : (Fin height → Nat → Bool) → Prop) :
    ¬∀p s,Two.CM.Terminates p s ↔ ∃t,test (look g w height (cm p s) t) := by
  intro a
  apply noCM h (w+height) (fun _ s => test (crop height s))
  intro p s
  rw [a]
  unfold sees
  simp only [cropped]

theorem logPath (w height : Nat) (test : (Fin height → Nat → Bool) → Prop) :
    ¬∀p s,Two.CM.Terminates p s ↔ ∃t,test (look (fun n => n) w height (cm p s) t) :=
  fixed ordinary w height test

end Rule30.TrackLyric.Epoch
