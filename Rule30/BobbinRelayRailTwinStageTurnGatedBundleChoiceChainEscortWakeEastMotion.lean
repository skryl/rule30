import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastFixed

/-!
A fixed two-site path can reconstruct the relevant initial row interval using only its observed bits. Each reverse pass consumes one tick of lookahead.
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

namespace East
open Rule30.TrackFront.Wake (Tile Key mass trim margin)

variable {x : Row} {a : Nat → Int} {f g : Tape} {n : Nat}

/-- A fixed schedule dictates which bit of the next pair has the current site. -/
def peelAt (a : Nat → Int) (f : Tape) : Tape := fun t =>
  let b := if a (t+1)=a t then (f (t+1)).1 else (f (t+1)).2
  (localRule b (f t).1 (f t).2,(f t).1)

def fetch (a : Nat → Int) (f : Tape) : Nat → Bool
  | 0 => (f 0).1
  | n+1 => fetch a (peelAt a f) n

theorem finite (a : Nat → Int) (h : ∀t≤n,f t=g t) : fetch a f n=fetch a g n := by
  induction n generalizing f g with
  | zero => rw [fetch,fetch,h 0 (Nat.le_refl _)]
  | succ n ih =>
    rw [fetch,fetch]
    apply ih
    intro t l
    rw [peelAt,peelAt,h t (by omega),h (t+1) (by omega)]

private theorem undoes (a b c : Bool) : localRule (localRule a b c) b c=a := by
  decide +revert +kernel

theorem invert (h : Walk a) (x : Row) :
    peelAt a (viewAt x a)=viewAt x (fun t => a t-1) := by
  funext t
  have r : (if a (t+1)=a t then (viewAt x a (t+1)).1 else (viewAt x a (t+1)).2)=
      Rule30.run x (t+1) (a t) := by
    dsimp only [viewAt,sample]
    rcases h t with e|e
    · rw [if_pos e,e]
    rw [if_neg (by omega),e,show a t-1+1=a t by omega]
  dsimp only [peelAt]
  rw [r,Rule30.run,Rule30.step]
  dsimp only [viewAt,sample]
  rw [undoes,show a t-1+1=a t by omega]

theorem offset (a : Nat → Int) (f : Tape) (n : Nat) :
    fetch a f n=fetch (fun t => a t-1) f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have w : peelAt a f=peelAt (fun t => a t-1) f := by
      funext i
      simp [peelAt]
    rw [fetch,fetch,w,ih]

theorem record (h : Walk a) (x : Row) (n : Nat) : fetch a (viewAt x a) n=x (a 0-n) := by
  induction n generalizing a with
  | zero => simp [fetch,viewAt,sample,Rule30.run]
  | succ n ih =>
    let b := fun t => a t-1
    have l : Walk b := by
      intro t
      dsimp only [b]
      rcases h t with e|e <;> omega
    have q : peelAt a (viewAt x a)=viewAt x b := invert h x
    rw [fetch,q,offset a,ih l]
    exact congrArg x (by dsimp only [b];omega)

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
