import Rule30.LampStopQuintWakeMeetHistory

/-!
An incoming pair suffices to deliver any chosen western command
on a specific visit. The initial command is independent of both
register bits and also works with an arbitrary eastern tail.
-/
namespace Rule30.LampStop.Quint.Wake.Meet
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}

def date (m : Nat) := 180*(m+1)
def start (m : Nat) : Int := 60*(↑m+1)
def plan (x : Row) (r : Nat) (y : Row) : Row := fun j =>
  if j<5-↑r then under (drive r) 5 r y j else x j

theorem front (l : 5-↑r+↑t≤j) : run (plan x r y) t j=run x t j := by
  apply light_cone
  intro k h _
  rw [plan,if_neg (by omega)]

theorem feed (h : Pair x (start m) b c) (y : Row) (l : t<date m) :
    Strip (frame (plan x (date m) y) t) (5-↑(date m)) 2 (drive (date m) t) := by
  intro k e
  rw [frame,front (by omega),show 5-↑(date m)+↑k+(↑t:Int)=↑t-↑(date m)+5+↑k by omega,
    date,history h l e,drive]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem back (h : Pair x (start m) b c) (y : Row) (l : j<5) :
    run (plan x (date m) y) (date m) j=y j := by
  have z := realized (t:=0) (j:=5) (d:=date m) (x:=plan x (date m) y)
      (c:=drive (date m)) (y:=y) (fun i l => if_pos l) (fun k l => by
        rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero];exact feed h y l) j l
  rwa [Nat.zero_add] at z

theorem separate (h : Pair x (start m) b c) (y : Row) :
    run (plan x (date m) y) (date m)=
    fun j => if j<5 then y j else run x (date m) j := by
  funext j
  by_cases l : j<5
  · rw [if_pos l,back h _ l]
  rw [if_neg l,front (by omega)]

theorem atVisit (h : Live x (start m) b i) :
    Live (run x (date m)) 0 b (stage i (2*(m+1))) := by
  have w := h.visit (2*(m+1))
  rw [show 90*(2*(m+1))=date m by unfold date;omega,
    show start m-30*↑(2*(m+1):Nat)=0 by unfold start;omega] at w
  exact w

theorem low (i : Index) (m : Nat) : lo (stage i (2*(m+1)))=lo i := by
  unfold lo stage
  dsimp only
  simp only [Nat.testBit_zero]
  rw [show (i.val+2*(m+1))%4%2=i.val%2 by omega]

end Rule30.LampStop.Quint.Wake.Meet
