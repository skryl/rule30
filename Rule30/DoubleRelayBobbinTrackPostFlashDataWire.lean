import Rule30.DoubleRelayBobbinTrackPostFlashDataView

/-! Exact stationary reads from either the ordinary or the edited
orbit, without simulating any irrelevant exterior. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
open Rotor.Front.Pair.Compass.Queue
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open View (width pack edit applyEdit forward)
set_option Elab.async false

variable (a b e f : Bool)

namespace View

def firstFrame (n : Nat) := edit (Ray.walk (pack n (fuel a b)) (tickA a b))
  (posA a b+width n-9) e

def pending (n : Nat) := Ray.walk (firstFrame a b e n) (tickB a b-tickA a b)

def lastFrame (n : Nat) := edit (pending a b e n) (posB a b+width n-9) f

theorem firstTop (n : Nat) :
    Top (afterA a b e) (9-↑(width n)+↑(tickA a b)) (firstFrame a b e n) := by
  have g := geometry a b
  have h : Top (board a b) (9-↑(width n)) (pack n (fuel a b)) := packed n _
  rw [afterA,siteA,
    show (↑(posA a b):Int)+↑(tickA a b)=
      9-↑(width n)+↑(tickA a b)+↑(posA a b+width n-9:Nat) by omega]
  exact applyEdit (forward h _) _ e

theorem nextTop (n : Nat) :
    Top (beforeB a b e) (9-↑(width n)+↑(tickB a b)) (pending a b e n) := by
  have g := geometry a b
  have v := forward (firstTop a b e n) (tickB a b-tickA a b)
  rw [show (9:Int)-↑(width n)+↑(tickA a b)+↑(tickB a b-tickA a b:Nat)=
    9-↑(width n)+↑(tickB a b) by omega] at v
  exact v

theorem lastTop (n : Nat) :
    Top (afterB a b e f) (9-↑(width n)+↑(tickB a b)) (lastFrame a b e f n) := by
  have g := geometry a b
  rw [afterB,siteB,
    show (↑(posB a b):Int)+↑(tickB a b)=
      9-↑(width n)+↑(tickB a b)+↑(posB a b+width n-9:Nat) by omega]
  exact applyEdit (nextTop a b e n) _ f

/-- A fixed moving cut through the initial periodic part. -/
def read (t : Nat) :=
  (Ray.walk (lastFrame a b e f 5) (t-tickB a b)).testBit (width 5-t-7)

theorem measured (t : Nat) (l : tickB a b≤t) (r : t+7≤width 5) :
    trial a b e f t 2=read a b e f t := by
  have g := geometry a b
  rw [trial,if_neg (by omega),if_neg (by omega)]
  have q := forward (lastTop a b e f 5) (t-tickB a b) (width 5-t-7)
  rw [show (9:Int)-↑(width 5)+↑(tickB a b)+↑(t-tickB a b:Nat)+↑(width 5-t-7:Nat)=2 by omega] at q
  exact q

end View

open View (pending)

set_option maxRecDepth 4096 in
theorem operands :
    beforeA a b (siteA a b)=a ∧ beforeB a b e (siteB a b)=(!b) := by
  have g := geometry a b
  have s := forward (top a b) (tickA a b) (posA a b-9)
  have t := View.nextTop a b e 0 (posB a b+width 0-9)
  rw [show Flare.site 0+↑(tickA a b)+↑(posA a b-9:Nat)=siteA a b by
    unfold siteA Flare.site; omega] at s
  rw [show (9:Int)-↑(width 0)+↑(tickB a b)+↑(posB a b+width 0-9:Nat)=siteB a b by
    unfold siteB; omega] at t
  rw [beforeA,s,t]
  cases a <;> cases b <;> cases e <;> decide +kernel

/-- The first edit does not perturb the second operand. -/
theorem actual :
    trial a b e f (tickA a b) (siteA a b)=xor a e ∧
    trial a b e f (tickB a b) (siteB a b)=xor (!b) f := by
  have g := geometry a b
  rw [trial,if_neg (by omega),if_pos (by omega),Nat.sub_self,run,
      trial,if_neg (by omega),if_neg (by omega),Nat.sub_self,run,
      afterA,afterB,change,change,if_pos rfl,if_pos rfl,
      (operands a b e).1,(operands a b e).2]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
