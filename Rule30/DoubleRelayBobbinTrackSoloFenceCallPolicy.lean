import Rule30.DoubleRelayBobbinTrackSoloFenceCallPulse
import Rule30.DoubleRelayBobbinTrackSoloFenceCausal

/-! A single-column controller for the entire western flight, including the
prior announcement. No observation at or after launch enters the compiler. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Policy
open Wire (pins Past lower_eq lower_same)

def boundary (u k : Nat) := u+2*k-10

def read (u k : Nat) (x : Row) (d : Nat) :=
  if d<boundary u k then Wire.choose u k x d
  else if d=boundary u k then probe u (u+k) x d
  else view 0 x d

def need (u k d : Nat) :=
  if d<boundary u k then Wire.request u k d else decide (d=boundary u k+1)

def trial (u k : Nat) (p : Past u k) (y : Row) (d : Nat) :=
  let launch := Wire.lower u k p y (u+k)
  if d<boundary u k then Wire.trial u k p y d
  else if d=boundary u k then
    Ruler.frame (Wire.set launch (11-↑u) true) (d+5-(u+k)) (11-↑d)
  else if d≤u+k then Wire.lower u k p y d (11-↑d)
  else Ruler.frame launch (d-(u+k)) (11-↑d)

variable {u k d : Nat} {x y : Row} {p : Past u k}

theorem port (u k : Nat) (l : 6<k) : Port (read u k) := by
  constructor
  · intro x y d a
    unfold read
    split
    · exact (Wire.port u k (by omega)).same a
    split
    · exact (Call.port u (u+k)).same a
    exact (direct 0).same a
  intro x y d a
  unfold read
  split
  · exact (Wire.port u k (by omega)).diff a
  split
  · exact (Call.port u (u+k)).diff a
  exact (direct 0).diff a

theorem agrees (a : pins u k x=p) (b : ∀i<11-(u:Int),x i=y i)
    (j : u<d) (h : d<boundary u k+5) (z : 6<k) :
    read u k x d=trial u k p y d := by
  have f (t : Nat) (l : t≤u+k) (i : Int) (r : i<11-(u:Int)) :
      Ruler.frame x t i=Wire.lower u k p y t i :=
    (lower_eq a t l i r).symm.trans (lower_same b t i r l)
  unfold read trial
  dsimp only
  unfold boundary at *
  split
  · exact Wire.agrees a b j (by omega) (by omega)
  split
  · rw [probe,if_neg (by omega)]
    exact Wire.covered (f _ (Nat.le_refl _)) (by omega) (by omega)
  rw [view,Nat.zero_add]
  split
  · exact f _ (by omega) _ (by omega)
  have g : Ruler.frame (Ruler.frame x (u+k)) (d-(u+k)) (11-↑d)=
      Ruler.frame (Wire.lower u k p y (u+k)) (d-(u+k)) (11-↑d) :=
    light_cone (fun _ _ r => f _ (Nat.le_refl _) _ (by omega))
  rwa [←Ruler.add,Nat.add_sub_of_le (by omega : u+k≤d)] at g

/-- Emit one bit at a time into a blank western field. -/
def control (u k : Nat) (p : Past u k) :=
  fill (trial u k p) (u+1) (need u k) (fun _=>false) (2*k-6)

theorem iterate (a : pins u k x=p) (y : Row) (n : Nat) (b : n≤2*k-6) (z : 6<k) :
    fill (read u k) (u+1) (need u k) (Wire.attach u x y) n=
      Wire.attach u x (fill (trial u k p) (u+1) (need u k) y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill,fill,ih (by omega)]
    have step (w : Row) : read u k (Wire.attach u x w) (u+1+n) =
        trial u k p w (u+1+n) :=
      agrees ((Wire.attach_pins u k x w).trans a) (fun _ v => if_pos v) (by omega)
        (by unfold boundary;omega) z
    rw [put,put,step]
    split
    · rfl
    funext i
    by_cases l : i<11-(u:Int)
    · simp [Wire.attach,Queue.Flare.Copy.flip,l]
    simp [Wire.attach,Queue.Flare.Copy.flip,l,show i≠11-(↑u+1+↑n) by omega]

end Policy

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
