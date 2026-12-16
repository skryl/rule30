import Rule30.DoubleRelayBobbinTrackSoloFenceSparse

/-! A receiver at 16 frees four western inputs for a prior readiness signal at 11.
The polarity correction below always uses the hypothetical high branch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {x y : Row} {u k d t : Nat}

def probe (u t : Nat) (x : Row) (d : Nat) :=
  if d≤u then view 0 x d
  else Ruler.frame (Wire.set (Ruler.frame x t) (11-↑u) true) (d+5-t) (11-↑d)

theorem port (u t : Nat) : Port (probe u t) := by
  constructor
  · intro x y d h
    unfold probe
    split
    · exact (direct 0).same h
    apply Ruler.same (a:=11-↑d) _ _ _ (Int.le_refl _)
    intro j l
    rw [Wire.set,Wire.set,Ruler.same h.through _ j l]
  intro x y d h
  unfold probe
  split
  · exact (direct 0).diff h
  have e := Ruler.front h t
  refine (Ruler.front (j:=11-↑d) ?_ (d+5-t)).1
  constructor
  · rw [Wire.set,Wire.set,if_neg (by omega),if_neg (by omega)]
    exact e.1
  intro j l
  rw [Wire.set,Wire.set,e.2 _ l]

/-- Sample before the marker. The effective flight is five ticks shorter
than the one that reaches the original site 11. -/
theorem value (l : 5<k) (a : u+k=t) (b : d+10=u+2*k) :
    probe u t x d = run (Wire.set (run x t) (11+↑k) true) (k-5) 16 := by
  have e : Wire.set (Ruler.frame x t) (11-↑u) true =
      HiddenTile.Fir.view (Wire.set (run x t) (11+↑k) true) (↑t) := by
    funext i
    rw [Wire.set,Ruler.frame,HiddenTile.Fir.view,Wire.set,Int.add_comm i]
    split <;> split <;> first | rfl | omega
  rw [probe,if_neg (by omega),e,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show ↑t+((11:Int)-↑d+↑(d+5-t:Nat))=16 by omega,show d+5-t=k-5 by omega]

theorem transmission (l : 5<k) (a : u+k=t) (b : d+10=u+2*k)
    (w : Wire.Open (run x t) (11+↑k) (k-5)) (p : probe u t x d=false) (v : Bool) :
    run (Wire.set (run x t) (11+↑k) v) (k-5) 16=(!v) := by
  rw [value l a b] at p
  have f := Wire.across_set w true (k-5) (Nat.le_refl _)
  have g := Wire.across_set w v (k-5) (Nat.le_refl _)
  rw [show (11:Int)+↑k-↑(k-5:Nat)=16 by omega] at f g
  rw [p,Bool.xor_false,Bool.xor_true] at f
  rw [f] at g
  exact (show ∀a b c : Bool,(!a ^^ c)=(a ^^ b) → c=(!b) by decide) _ _ _ g

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
