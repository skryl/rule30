import Rule30.MovingReelDrainClock

/-! Each individual physical edit suppresses every future alarm. -/
namespace Rule30.MovingReel
namespace Drain
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Fast (Clock Top)
open Watched.Control.Motion.Vault hiding frame
open Ruler (frame)

def alter (t j : Nat) := Retry.toggle (run plain t) (start+↑j+↑t)
def blocks (t j : Nat) :=
  let a := Ray.walk jacket t
  let b := a ^^^ 2^j
  shared (156-t) a b && (Ray.walk b (156-t)).testBit 0

theorem quiet {t j : Nat} (l : t≤156) (e : blocks t j=true) : ¬rings (alter t j) := by
  have y := shared.edited (top.run t) j
  let u := Retry.toggle (frame plain t) (start+↑j)
  have z (i : Int) : frame u (156-t) i=run (alter t j) (156-t) (i+156) := by
    have a : u=ForwardLoom.Braid.view (alter t j) t := by
      funext p
      simp only [u,alter,frame,ForwardLoom.Braid.view,Retry.toggle,Int.add_comm (↑t) p,
        show p+↑t=start+↑j+↑t ↔ p=start+↑j by omega]
    rw [a,frame,ForwardLoom.Braid.view_run,ForwardLoom.Braid.view,
      show (t:Int)+(i+↑(156-t:Nat))=i+156 by omega]
  unfold blocks at e
  dsimp only at e
  rw [Bool.and_eq_true] at e
  have h : Key.Open (run (alter t j) (156-t)) station false := by
    apply inheritKey opening
    intro i r
    have p := shared.prefix (top.run t) y e.1
      (by intro q g;rw [Retry.toggle,if_neg (by omega)]) (i-156) (by unfold start;omega)
    rw [←Ruler.add,Nat.add_sub_of_le l] at p
    change frame u _ _=frame plain 156 _ at p
    rw [z,frame,show i-156+156=i by omega,show i-156+↑(156:Nat)=i by omega] at p
    exact p
  have s : Key.begins (alter t j) := by
    obtain ⟨a,k,p,r⟩ := Key.displacement h
    have g : -11≤Key.correction k := by unfold Key.correction;repeat' first | split | omega
    rw [show Key.correction (Key.index false)=0 by decide,
      show Key.address station=1494 by decide] at r
    refine ⟨Key.phase k+(2-a),?_⟩
    intro i w
    rw [p.1 _ (by omega),show Key.phase k+(2-a)+(i-2)=Key.phase k+(i-a) by omega]
  have p := (shared.at y (156-t)).trans e.2
  change frame u _ start=true at p
  rw [z,show start+156=Key.tap station by unfold start;omega] at p
  rw [Key.exact s h,p]
  decide

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem four :
    ¬rings (alter 3 203) ∧ ¬rings (alter 21 200) ∧ ¬rings (alter 33 200) ∧
      ¬rings (alter 57 198) :=
  ⟨quiet (by decide) (by decide +kernel),quiet (by decide) (by decide +kernel),
    quiet (by decide) (by decide +kernel),quiet (by decide) (by decide +kernel)⟩

end Drain
end Rule30.MovingReel
