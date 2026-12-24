import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagWindow

/-! Ordinary Rule 30 produces a continuous binary pair trace. Cut at the clock events selected by Escort, the strips alone give successive arguments. Their inverse is external. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

open Flow.Paths (Point)
open Junction (repeatable)
variable {M : Machine} {x : Row} {G d i k A B : Nat} {p q b c : Point}

theorem strips {u v u' v' : Tape}
    (l : ∀t≤A+length G d,u t=u' t) (r : ∀t≤B+length G d,v t=v' t) :
    result G d A B u v=result G d A B u' v' := by
  rw [result,result,limited l,limited r]

theorem source (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q)
    (u : knocks x G M.d p b) (w : knocks x G M.d q c)
    (l : budget G M.d (iterateSource M.next i k)≤A)
    (m : budget G M.d (iterateSource M.next i (k+1))≤B) :
    result G M.d A B (clip x b.1) (clip x c.1)=iterateSource M.next i (k+1) := by
  have y := rates h
  have e : 0<pitch G M.d := Nat.lt_of_lt_of_le y.1 y.2.1
  rw [result,recoverAt h g v f s w m,recoverAt h g v f r u l,distance,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ e]

/-- Accept a complete inter-turn strip, without being given the argument or dates.
    Only its own length and the fixed width of the program are used here. -/
def crop (G d : Nat) (u v : Point) := v.1-u.1-1-length G d

theorem roomBefore (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q)
    (u : knocks x G M.d p b) (w : knocks x G M.d q c) :
    budget G M.d (iterateSource M.next i k)≤crop G M.d b c ∧
    b.1+(crop G M.d b c+length G M.d)+1=c.1 := by
  rw [←(only h g.1.1 v f r).mp u,←(only h g.1.1 v f s).mp w]
  have z := finished h g v f r s
  unfold crop
  omega

theorem whole {a e : Point} (h : Room M G) (g : Flash.Fast M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q)
    (t : Visit x G M.d (k+2) a) (u : knocks x G M.d p b)
    (w : knocks x G M.d q c) (z : knocks x G M.d a e) :
    result G M.d (crop G M.d b c) (crop G M.d c e) (clip x b.1) (clip x c.1)=
      iterateSource M.next i (k+1) :=
  source h g v f r s u w (roomBefore h g v f r s u w).1 (roomBefore h g v f s t w z).1

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
