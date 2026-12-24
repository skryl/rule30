import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeClock

/-! One pair moving one cell west or standing still recovers the western half of its starting row. Each reverse pass consumes one more sample. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

variable {M : Machine} {x : Row} {G j N : Nat} {a : Nat → Int}

/-- Undo one western cell. The next sample brackets the current location. -/
def back (a : Nat → Int) (f : Tape) : Tape := fun t =>
  (localRule (if a (t+1)=a t then (f (t+1)).1 else (f (t+1)).2) (f t).1 (f t).2,
   (f t).1)

def bit (a : Nat → Int) (f : Tape) : Nat → Bool
  | 0 => (f 0).1
  | n+1 => bit a (back a f) n

private theorem undo (b c d : Bool) : localRule (localRule b c d) c d=b := by
  cases b <;> cases c <;> cases d <;> rfl

theorem step (w : Walk a) (x : Row) (z : Int) :
    back a (viewAt x (fun t => a t+z)) = viewAt x (fun t => a t+(z-1)) := by
  funext t
  dsimp only [back,viewAt,sample]
  have h : (if a (t+1)=a t then Rule30.run x (t+1) (a (t+1)+z)
      else Rule30.run x (t+1) (a (t+1)+z+1))=Rule30.run x (t+1) (a t+z) := by
    split
    · rename_i e;rw [e]
    · have := w t
      rw [show a (t+1)+z+1=a t+z by omega]
  rw [h,Rule30.run,Rule30.step,undo,show a t+z-1=a t+(z-1) by omega,
    show a t+(z-1)+1=a t+z by omega]

theorem reaches (w : Walk a) (x : Row) (z : Int) (n : Nat) :
    bit a (viewAt x (fun t => a t+z)) n=x (a 0+z-n) := by
  induction n generalizing z with
  | zero => simp [bit,viewAt,sample,Rule30.run]
  | succ n ih =>
    rw [bit,step w,ih,show a 0+(z-1)-n=a 0+z-↑(n+1:Nat) by omega]

theorem bounded {f g : Tape} (a : Nat → Int) (e : ∀t≤j,f t=g t) :
    bit a f j=bit a g j := by
  induction j generalizing f g with
  | zero => rw [bit,bit,e 0 (Nat.le_refl _)]
  | succ j ih =>
    rw [bit,bit]
    apply ih
    intro t l
    rw [back,back,e t (by omega),e (t+1) (by omega)]

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
