import Rule30.BobbinRelayRailTwentyThreeClip
import Rule30.TransitPanelReturn

/-!
Cut a finite gap out of the common eastern clock. Increasing its
length by one can only change a single initial site. Every moving
observation with a finite lower spatial bound is periodic from the
start. Its eventual firing is therefore a finite test.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Switch
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
open Ruler (frame)
open Transit.Panel (Matches)
variable {x y : Row} {p j : Int} {a : Data} {k r d t : Nat}

def start (k : Nat) := 46*k+3
def gap (k : Nat) (a : Data) (r : Nat) : Row := fun j =>
  if ↑(start k)≤j ∧ j<↑(start k+r:Nat) then false else board 0 a j

theorem empty (k : Nat) (a : Data) : gap k a 0=board 0 a := by
  funext i;rw [gap,if_neg (by omega)]

theorem adjacent (k : Nat) (a : Data) (r : Nat) (i : Int) (h : i≠↑(start k+r:Nat)) :
    gap k a (r+1) i=gap k a r i := by
  rw [gap,gap];split <;> split <;> first |rfl|omega

theorem bridge (h : 2*t<r) (k : Nat) (a : Data) (i : Int) (l : i≤0) :
    frame (gap k a r) t i=frame (clip k a) t i := by
  apply light_cone
  intro u _ e
  rw [gap,clip,start];split <;> split <;> first |rfl|omega

theorem safe (k : Nat) (a : Data) (r t : Nat) (h : t≤23*k) (i : Int) (l : i≤2) :
    frame (gap k a r) t i=frame (board 0 a) t i := by
  apply light_cone
  intro u _ e
  rw [gap,if_neg (by unfold start;omega)]

theorem root (h : Matches x (board 0 a) p) (l : -1≤p) :
    Matches (frame x 23) x p := by
  apply (h.time 23).join
  apply Matches.join _ h.swap
  intro i e
  rw [frame,show 23=23*1 from rfl,orbit,board,board,if_pos (by omega),
    if_pos (by omega),show i+↑(23*1:Nat)-(0+↑(23*1:Nat))=i-0 by omega]

theorem extend (h : Matches (frame x 23) x p) (d : Nat) :
    Matches (frame x (23*2^d)) x (p-↑d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,show p-↑(d+1:Nat)=p-↑d-1 by omega]
    exact ih.twice

def span (k r d : Nat) := 23*2^(start k+r+d)

theorem returns (k : Nat) (a : Data) (r d : Nat) :
    Matches (frame (gap k a r) (span k r d)) (gap k a r) (-↑d-1) := by
  let p : Int := ↑(start k+r:Nat)-1
  have a' : Matches (gap k a r) (board 0 a) p := by
    intro i hi
    rw [gap,if_neg (by unfold p at hi;omega)]
  have z := extend (root a' (by unfold p;omega)) (start k+r+d)
  rw [show p-↑(start k+r+d:Nat)= -↑d-1 by unfold p;omega] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Switch
