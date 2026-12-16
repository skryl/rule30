import Rule30.CyclicScanShuttleFlight

/-! Any number of simultaneous pair updates may precede a stationary
return of the three-way outlet. The number fixes the distance, so each
completed pass returns to the same physical sites on every input. -/
namespace Rule30.CyclicScan.Shuttle
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
set_option Elab.async false

structure Card where
  ticks : Nat
  positive : 1≤ticks
  transform : Update
  load : Row → Row
  pins : ∀{x y : Row} {n : Nat}, Pins x n y → Pins (load x) (ticks+n) (load y)
  returns : ∀{x y : Row} {z : Bits}, Twin.Station x (load y) z →
    Twin.Station (run x ticks) y (transform z)

def distance (k : Nat) := 88+75*k
def duration (k : Nat) := 12983+907*k
def supply (p : Twin.Code) (k : Nat) (y : Row) :=
  Twin.stack p 0 (outlet (distance k) y) k

variable {x y : Row} {k n : Nat} {p : Twin.Code} {z : Bits}

theorem stackSame (p : Twin.Code) (m k : Nat) (h : Pins x n y) :
    Pins (Twin.stack p m x k) (232*k+n) (Twin.stack p m y k) := by
  induction k generalizing m with
  | zero => simpa [Twin.stack] using h
  | succ k ih =>
    rw [Twin.stack,Twin.stack,show 232*(k+1)+n=232+(232*k+n) by omega]
    exact Twin.preserves _ true (ih _)

theorem supplySame (p : Twin.Code) (k : Nat) (h : Pins x n y) :
    Pins (supply p k x) (duration k+n) (supply p k y) := by
  have u := stackSame p 0 k (outletSame (distance k) h)
  rwa [show 232*k+(12191+9*distance k+n)=duration k+n by unfold duration distance;omega] at u

theorem rail (h : Twin.Station x (supply p k y) z) :
    Port (after x (157*k+164) (Twin.site k-73))
      (wire (distance k) y) (Twin.eval p 0 z k) := by
  have g := output (d:=distance k) (y:=y)
    (Twin.Station.finite (p:=p) (n:=0) (k:=k) (y:=outlet (distance k) y) h)
  rwa [Twin.atRound,Twin.combine,show Twin.site k+ -73=Twin.site k-73 by omega] at g

theorem again (h : Twin.Station x (supply p k y) z) :
    Twin.Station (run x (duration k)) y (returned (Twin.eval p 0 z k)) := by
  have u := (rail h).next
  have e : after (after x (157*k+164) (Twin.site k-73))
      (17+travel (distance k)) (↑(distance k)-15)=run x (duration k) := by
    rw [Twin.combine]
    funext i
    rw [after,view]
    unfold travel span distance duration Twin.site
    congr 1 <;> omega
  rwa [e] at u

def sweep (p : Twin.Code) (k : Nat) : Card where
  ticks := duration k
  positive := by unfold duration;omega
  transform z := returned (Twin.eval p 0 z k)
  load := supply p k
  pins := supplySame p k
  returns := again

theorem wired (z : Bits) :
    (returned z).1=z.1 ∧ (z.1=false → (returned z).2=z.2) ∧ returned (returned z)=returned z := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> decide

end Rule30.CyclicScan.Shuttle
