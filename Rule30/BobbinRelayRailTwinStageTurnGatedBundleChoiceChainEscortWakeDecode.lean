import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakePeriod

/-!
An executable westward decoder from just two stationary binary traces. The prefix bound charges the full lookahead and makes no assumptions about the future of an unobserved cell.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {x : Row} {a : Int} {N w s : Nat}

abbrev Tape := Nat → Bool × Bool

/-- One reverse pass. The last pair in a finite input is consumed. -/
def peel (f : Tape) : Tape :=
  fun t => (localRule (f (t+1)).1 (f t).1 (f t).2,(f t).1)

def decode (f : Tape) : Nat → Bool
  | 0 => (f 0).1
  | n+1 => decode (peel f) n

private theorem undo (a b c : Bool) : localRule (localRule a b c) b c=a := by
  decide +revert +kernel

theorem one (x : Row) (a : Int) : peel (sample x a)=sample x (a-1) := by
  funext t
  dsimp only [peel,sample]
  rw [Rule30.run,Rule30.step,undo,show a-1+1=a by omega]

theorem read (x : Row) (a : Int) (s : Nat) : decode (sample x a) s=x (a-s) := by
  induction s generalizing a with
  | zero => simp [decode,sample,Rule30.run]
  | succ s ih =>
    rw [decode,one,ih,show a-1-s=a-↑(s+1:Nat) by omega]

theorem finite {f g : Tape} (p : ∀t≤s,f t=g t) :
    decode f s=decode g s := by
  induction s generalizing f g with
  | zero => rw [decode,decode,p 0 (Nat.le_refl _)]
  | succ s ih =>
    rw [decode,decode]
    apply ih
    intro t y
    rw [peel,peel,p t (by omega),p (t+1) (by omega)]

def mismatch (f : Tape) (w s : Nat) := decode f (s+w) != decode f s
def estimate (f : Tape) (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if mismatch f w (k+1) then k+1 else estimate f w k

theorem short {f g : Tape} (p : ∀t≤N+w,f t=g t) :
    estimate f w N=estimate g w N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have a := finite (s:=n+1) (f:=f) (g:=g) (fun t l => p t (by omega))
    rw [estimate,estimate,mismatch,mismatch,a,finite p,ih fun t l => p t (by omega)]

theorem learnt {f : Tape} (p : mismatch f w s=true)
    (q : ∀z>s,mismatch f w z=false) (h : s≤N) :
    estimate f w N=s := by
  induction N with
  | zero => rw [estimate];omega
  | succ n ih =>
    rw [estimate]
    by_cases l : s=n+1
    · rw [l] at p ⊢;simp [p]
    rw [q _ (by omega)]
    exact ih (by omega)

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
