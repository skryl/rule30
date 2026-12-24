import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeFixed

/-!
The rightmost difference between a row and a time-delayed copy persists at speed one. Its bare bit has the prescribed antiperiod at every phase.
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

namespace Dial

variable {x : Row} {s a : Int} {D t : Nat}

/-- A constant speed +1 observer. The argument s is its site at tick zero. -/
def ray (x : Row) (s : Int) (t : Nat) := Rule30.run x t (s+↑t)

def Different (x : Row) (D t : Nat) (s : Int) :=
  ray x s (t+D)≠ray x s t

def Rightmost (x : Row) (D t : Nat) (s : Int) :=
  Different x D t s ∧ ∀a>s,ray x a (t+D)=ray x a t

theorem update (x : Row) (s : Int) (t : Nat) :
    ray x s (t+1)=localRule (ray x s t) (ray x (s+1) t) (ray x (s+2) t) := by
  dsimp only [ray]
  rw [Rule30.run,Rule30.step,show s+↑(t+1:Nat)-1=s+↑t by omega,
    show s+↑(t+1:Nat)+1=s+2+↑t by omega,
    show s+↑(t+1:Nat)=s+1+↑t by omega]

theorem forward (h : ∀a>s,ray x a (t+D)=ray x a t) :
    ∀a>s,ray x a (t+1+D)=ray x a (t+1) := by
  intro a l
  rw [show t+1+D=t+D+1 by omega,update,update,h _ l,h _ (by omega),h _ (by omega)]

theorem advance (f : Rightmost x D t s) : Rightmost x D (t+1) s := by
  refine ⟨?_,forward f.2⟩
  have y : ∀a b c d : Bool,a≠b → localRule a c d≠localRule b c d := by decide
  rw [Different,show t+1+D=t+D+1 by omega,update,update,f.2 (s+1) (by omega),f.2 (s+2) (by omega)]
  exact y _ _ _ _ f.1

theorem persists (f : Rightmost x D 0 s) (t : Nat) : Rightmost x D t s := by
  induction t with
  | zero => exact f
  | succ t ih => exact advance ih

theorem flip (f : Rightmost x D 0 s) (t : Nat) : ray x s (t+D)=(!ray x s t) := by
  have y : ∀a b : Bool,a≠b → a=(!b) := by decide
  exact y _ _ (persists f t).1

theorem nested (f : Rightmost x D 0 s) (g : Rightmost x (D*2) 0 a) : a<s := by
  apply Int.lt_of_not_ge
  intro e
  apply g.1
  rw [show 0+D*2=0+D+D by omega]
  by_cases z : a=s
  · rw [z,flip f,flip f,Bool.not_not]
  rw [(persists f (0+D)).2 _ (by omega),f.2 _ (by omega)]

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
