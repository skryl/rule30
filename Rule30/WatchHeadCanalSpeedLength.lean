import Rule30.WatchHeadCanalSpeedSearch

/-! Sharp minimum of the launch factor at a specified length.
The equality case for the rate is deliberately omitted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
open Fast (Clock)
open Compass.Pulse (Word)
variable {e : Encoding} {c : Clock} {w v : Word} {p : Plan.Target}
  {a b d k u : Nat} {r : Int}

theorem closed (m : Nat) : 7*low m=32*8^m+17 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ,low,floor]
    unfold low at ih;omega

theorem formulaMinimum (m : Nat) : low m=(32*8^m+17)/7 := by
  have := closed m;omega

theorem endpoint (m : Nat) :
    ¬Fits (low m-4) (low m) (true::List.replicate m false) := by
  have q : 4≤low m := by unfold low;omega
  rw [Fits,attained,show low m-(low m-4)=4 by omega];omega

theorem tailRate {n : Nat} (h : a<b) (l : b≤8^n)
    (q : Halts CTS.next p.marked (CTS.initial p.prog w) → Reaches e w r d a b n p) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ decideBy e w r d a b p=true :=
  byLength (longEnough h l) q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
