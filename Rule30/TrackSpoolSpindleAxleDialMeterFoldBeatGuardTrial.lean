import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardSource

/-!
Translate the one-cell intervention to ordinary sites on the guarded
row. At the new checkpoint the actual edited row has exactly the
remaining controller preparation. Before it the probe is unaffected.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Zero (Pending)
open Ruler (frame)
open Bank (Mark)
open HiddenTile.Cascade (set)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1350000
set_option maxRecDepth 4400

def prepared (x y : Row) (j : Int) (T : Nat) :=
  lane x (receiver (edge j T) y) j T
def pin (z : Int) (u : Nat) (o : Int) := z+6+↑u-o
def trial (x : Row) (u : Nat) (p : Int) (d : Bool) := set (Rule30.run x u) p d

variable {x y : Row} {z j : Int} {u T L t n k m s : Nat} {b v d : Bool}

theorem probe (x : Row) (o : Int) (t : Nat) (i : Int) :
    Rule30.run (view x o) t i = frame x t (o+i-↑t) := by
  have a := congrFun (focus x o t) (i-↑t)
  change frame (view x o) t (i-↑t)=frame x t (o+(i-↑t)) at a
  rwa [frame,Int.sub_add_cancel,←Int.add_sub_assoc] at a

theorem branch (x : Row) (o z : Int) (u t : Nat) (d : Bool) :
    Rule30.run (trial (view x o) u (pin z u o) d) t =
      view (changed x u z d (u+t)) (o-↑(u+t:Nat)) := by
  have e : trial (view x o) u (pin z u o) d=
      view (Reel.change (frame x u) z d) (o-↑u) := by
    funext i
    rw [trial,HiddenTile.Cascade.set,probe,view,Reel.change,HiddenTile.Cascade.set,pin,show o+i-↑u=o-↑u+i by omega]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  rw [e,changed,Nat.add_sub_cancel_left]
  funext i
  rw [probe,view,show o-↑u+i-↑t=o-↑(u+t:Nat)+i by omega]

theorem agreement (x y : Row) (j : Int) (T : Nat) : Agree (prepared x y j T) x j := by
  intro i l
  rw [prepared,lane,Port.mount,Drive.board,if_neg (by unfold west;omega),line,if_neg (by omega)]

theorem quietTrial (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row)
    (l : u+t<date T) (q : j+2*↑t≤z+6) (d : Bool) :
    ¬Probe.detector.fires (Rule30.run (trial (entry x y j T) u (pin z u (offset j T)) d) t) := by
  have g := silent h a y l
  intro p
  apply g
  rw [Probe.fires]
  intro i
  let f := prepared x y j T
  change Probe.detector.fires (Rule30.run
    (trial (view f (offset j T)) u (pin z u (offset j T)) d) t) at p
  have w := (Probe.fires _).mp p i
  rw [branch,view] at w
  have r := lower f (show u≤u+t by omega) z d (j:=j) (by rwa [Nat.add_sub_cancel_left])
  have m : offset j T≤j := by unfold offset edge west date nominal length;omega
  rw [r _ (by omega)] at w
  change Rule30.run (view f (offset j T)) (u+t) _=_
  rw [probe,show offset j T+(-36+↑i.val)-↑(u+t:Nat)=offset j T-↑(u+t:Nat)+(-36+↑i.val) by omega]
  exact w

theorem reroute (e : Cut T s k) (h : Pending x j (T+wait n v) true) (a : 12∣T)
    (y : Row) (g : u≤s) (r : j+2*↑(s-u:Nat)≤z+6)
    (p : Pending (changed x u z d s) j (T-s+wait m b) true) :
    Contact.Landed (trial (entry x y j T) u (pin z u (offset j T)) d) y
      (decide (m=0) && !b) (date T-u) := by
  let f := prepared x y j T
  let w := trial (entry x y j T) u (pin z u (offset j T)) d
  have l : s≤date T := by have := e.early;unfold date nominal;omega
  have j0 : s≤T := e.early
  have q : j+2*↑(s-u:Nat)≤z+6 := r
  have c : Pending (changed f u z d s) j (T-s+wait m b) true := by
    apply p.east
    intro i v
    by_cases t : j≤i
    · exact same (agreement x y j T) u z d s _ t
    rw [lower f g z d r _ (by omega),lower x g z d r _ (by omega)]
    have z0 : Agree f x (j-24) := by
      intro i l
      by_cases o : j≤i
      · exact agreement x y j T _ o
      unfold f
      rw [prepared,lane,Port.mount,Drive.board,if_neg (by unfold west;omega)]
      have m0 := head (literal x j (length T))
      have m1 : Border x j := by simpa [Ruler.origin] using h.1 0 (by omega)
      have w := (m0 (i-(j-24)).toNat (by omega)).symm.trans (m1 _ (by omega))
      rwa [show j-24+↑(i-(j-24)).toNat=i by omega] at w
    exact z0.front s _ v
  have e' := e.resume (y:=y) h a (lower f g z d q) c
  have f0 : Contact.Landed (Rule30.run w (s-u)) y (decide (m=0) && !b) (date T-s) := by
    change Contact.Landed (Rule30.run (trial (view f (offset j T)) u (pin z u (offset j T)) d)
      (s-u)) _ _ _
    rw [branch,Nat.add_sub_of_le g]
    exact e'
  have u0 : Rule30.run w (date T-u)=Rule30.run (Rule30.run w (s-u)) (date T-s) := by
    rw [←run_add,show s-u+(date T-s)=date T-u by omega]
  refine ⟨?_,?_,?_⟩
  · intro t a'
    by_cases c' : t<s-u
    · exact quietTrial h a y (by omega) (by omega) d
    change ¬ Probe.detector.fires (Rule30.run w t)
    rw [show t=s-u+(t-(s-u)) by omega,run_add]
    exact f0.silent _ (by omega)
  · intro i r
    exact (congrFun u0 i).trans (f0.west i r)
  exact (congrFun u0 7).trans f0.data

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
