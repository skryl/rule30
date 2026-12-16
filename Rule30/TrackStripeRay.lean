import Rule30.TrackStripeClock

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

def raw (u : Word) (a d : Nat) :=
  run (input u) (a+delay d) (origin u a-↑d+↑(delay d))

def EndAt (u : Word) (a d : Nat) := First (fun i => raw u a i=false) 0 d

theorem pair (u : Word) (a m : Nat) :
    let x := origin u a-↑(m+1:Nat)
    raw u a (2*m+1)=run (input u) (a+(m+1)) (x+1) ∧
    raw u a (2*m+2)=run (input u) (a+(m+1)) x := by
  dsimp only
  rw [raw,raw,show delay (2*m+1)=m+1 by unfold delay;omega,
    show delay (2*m+2)=m+1 by unfold delay;omega]
  constructor <;> congr 1 <;> omega

theorem high (u : Word) (d : Nat) :
    run (input u) (delay d) (edge u-↑d+↑(delay d))=true := by
  cases v : delay d with
  | zero =>
    have : d=0 := by unfold delay at v;omega
    simp only [this,Int.natCast_zero,Int.sub_zero,Int.add_zero,run]
    exact beginAt u
  | succ m =>
    rcases show d=2*m+1 ∨ d=2*m+2 by unfold delay at v;omega with l|l
    · rw [show edge u-↑d+↑(m+1:Nat)=edge u-↑m by omega,
        run,step,(left u m).2 _ (by omega),(left u m).1,localRule,Bool.true_or];rfl
    rw [show edge u-↑d+↑(m+1:Nat)=edge u-↑(m+1:Nat) by omega,(left u _).1]

theorem shiftedBit (u : Word) (a d : Nat) :
    raw u a d=run (Ruler.frame (input u) a) (delay d)
      (edge u-↑d+↑(delay d)) := by
  rw [raw,run_add];unfold Ruler.frame;rw [shifted]
  congr 1;unfold origin;omega

theorem mark (u : Word) {a j : Nat} (w : 0<a) (r : level a=j+1) :
    Rightmost (Ruler.frame (input u) a) (input u) (edge u-↑(depth u (j+1))) := by
  obtain ⟨m,z⟩ := odd _ w
  rw [r,Nat.pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc] at z
  rw [z]
  have y := ruler u (2^j*(2*m+1)) (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  rw [rank (location j m)] at y;exact y

end Rule30.TrackStripe
