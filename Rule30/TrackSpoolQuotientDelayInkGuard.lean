import Rule30.TrackSpoolQuotientDelaySpreadInput

/-!
Each protected tap has at least 26 zero neighbors to its east at
contact. Its literal bit therefore remains unchanged during the next
thirteen ordinary ticks, including under edits of both live heads.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread.Ink
open Order (Word)
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def Quiet (x : Row) (j : Int) :=
  ∀ d : Nat,0<d → d≤26 → x (j+↑d)=false

theorem held {x : Row} {j : Int} (h : Quiet x j) :
    frame x 13 j=x j := by
  have e (r : Nat) (d : Nat) (l : d+2*r≤26) :
      frame x r (j+↑d)=x (j+↑d) := by
    induction r generalizing d with
    | zero => rw [Ruler.origin]
    | succ r ih =>
      rw [HiddenTile.advance,show j+↑d+1=j+↑(d+1:Nat) by omega,
        show j+↑d+2=j+↑(d+2:Nat) by omega,ih d (by omega),ih (d+1) (by omega),
        ih (d+2) (by omega),h (d+1) (by omega) (by omega),h (d+2) (by omega) (by omega)]
      simp [localRule]
  simpa using e 13 0 (by decide)

theorem stable (m i z k : Nat) (h : k<dial.tap i) :
    lens (dial.state (m+2^i*z)) k=lens (dial.state m) k := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (dial.same lawful _ i k h).trans ih

theorem previous {i k m : Nat} (p : 0<i) (e : m<room wide i)
    (l : k<dial.tap (wide i)) (r : dial.tap (wide i)≤k+26) (z : Nat) :
    flow (146+68*(m+2^wide i*z)) seed k=false := by
  have a : 2*(146+68*m)+26<wide i := by
    cases i with
    | zero => omega
    | succ i => rw [room] at e;rw [wide];omega
  have f := atLeast (wide i)
  have s (u : Nat) : lens (dial.state u)=flow (146+68*u) seed := by
    simp only [lens,Odometer.Clock.state,dial]
    rw [laps,Time.twice,Nat.add_comm 146,roll]
  rw [←s,stable _ _ _ _ l,s]
  exact (front _).2 _ (by omega)

theorem margin {i m : Nat} (p : 0<i) (e : m<room wide i) (w : Word)
    (k : Nat) (l : k<w.length) {d : Nat}
    (u : d<dial.tap (wide (i+k))) (r : dial.tap (wide (i+k))≤d+26) :
    flow (146+68*(m+standard.pack i w)) seed d=false := by
  induction w generalizing i m k with
  | nil => simp at l
  | cons b w ih =>
    cases k with
    | zero =>
      obtain ⟨z,y⟩ := standard.multiple i (b::w)
      rw [y]
      exact previous p e u r z
    | succ k =>
      rw [show i+(k+1)=i+1+k by omega] at u r
      rw [Layout.pack,←Nat.add_assoc]
      exact ih (by omega) (standard.forward i m e b) k (by simp at l;exact l) u r

theorem far (k : Nat) : standard.site (1+k)< -36 := by
  have h := atLeast (standard.pos (1+k))
  have e := standard.ordered (show 0<1+k by omega)
  have b : standard.pos 0=293 := rfl
  unfold Layout.site ray
  omega

end Rule30.TrackSpool.Quotient.Delay.Spread.Ink
