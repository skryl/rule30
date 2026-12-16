import Rule30.TagRelayApexCommand
import Rule30.TagRelayApexCross
import Rule30.TagRelayApexLift
import Rule30.TagRelaySixteenSwitchRun
import Rule30.HiddenTileHollySupply

/-! A stationary register can change alphabet, run a whole moving
four-bit program, and change back. The initial distance accounts
for the westward displacement of every operation. -/
namespace Rule30.TagRelay
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)

namespace Sixteen.Switch

variable {x y : Row} {j : Int}

private theorem install_same (t w z c : Nat) (l : j<0)
    (h : ∀r : Int,j+↑w≤r → r<0 → x r=y r) :
    Direct.install t w z c x j=Direct.install t w z c y j :=
  Direct.agrees (n:=(-j-↑w).toNat) (fun r a b => h r (by omega) b)
    _ _ _ _ j (by omega) l

private theorem Op.same (u : Op) (l : j<0)
    (h : ∀r : Int,j+↑u.ticks+↑u.distance≤r → r<0 → x r=y r) :
    u.issue x j=u.issue y j := by
  cases u with
  | spin k =>
    have s : (List.replicate k 431285).all guard=true := by
      have w := Home.Four.advanceSafe
      change (guard 431285 && true)=true at w
      simp only [Bool.and_true] at w
      simp [w]
    apply Home.batchSame _ s l
    intro k p q
    simp only [List.length_replicate] at p
    simp only [Op.ticks,Op.distance] at h
    exact h k (by omega) q
  | key b =>
    apply install_same _ _ _ _ l
    intro k p q
    simp only [Op.ticks,Op.distance] at h
    exact h k (by omega) q
  | wide b =>
    apply install_same _ _ _ _ l
    intro k p q
    apply h _ _ q
    cases b <;> simp [Wide.width,Wide.ticks,Op.ticks,Op.distance] at * <;> omega

theorem issue_same (p : Program) (l : j<0)
    (h : ∀r : Int,j+↑(ticks p)+↑(distance p)≤r → r<0 → x r=y r) :
    issue p x j=issue p y j := by
  induction p generalizing j with
  | nil => exact h _ (by simp [ticks,distance]) l
  | cons u p ih =>
    apply u.same l
    intro k a b
    apply ih b
    intro v r s
    rw [ticks,distance] at h
    exact h _ (by omega) s

end Sixteen.Switch

namespace Apex.Bridge
open Rule30.TagRelay.Sixteen.Switch (Program)
open Rule30.TagRelay.Sixteen.Switch.Op (wide spin)

variable {x y : Row} {i : Nibble} {j : Int}

private theorem cross_same (_l : j<0)
    (h : ∀r : Int,j+249≤r → r<0 → x r=y r) : Cross.supply x j=Cross.supply y j := by
  rw [Cross.supply,Cross.supply]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro r a b
    rw [view,view]
    apply Home.batchSame _ Cross.land_safe (by omega)
    intro v e u
    have : Cross.land.length=13 := rfl
    exact h v (by omega) u
  rfl

def gap (p : Program) := 1399+Sixteen.Switch.distance p
def date (p : Program) := 18014+Sixteen.Switch.ticks p+10*Sixteen.Switch.distance p
def station (p : Program) (i : Nibble) :=
  Lift.arrive (Sixteen.Switch.eval p (Cross.arrive i))
def drive (p : Program) (y : Row) :=
  Cross.issue (gap p) (Sixteen.Switch.issue p (Lift.supply y))

theorem send (p : Program) (h : Ready x (drive p y) i) :
    Ready (run x (date p)) y (station p i) := by
  have c := Cross.arrived (n:=gap p) (y:=Sixteen.Switch.issue p (Lift.supply y)) h
    (by unfold gap;omega)
  have m := Sixteen.Switch.execute p c
  have w := Lift.landed m
  have e : view (run (view (run (view (run x (3581+10*gap p)) (↑(gap p)-1229))
      (Sixteen.Switch.ticks p)) (-↑(Sixteen.Switch.distance p))) 443) (-170)=
      run x (date p) := by
    funext k
    rw [Fir.view_run,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view,date,gap]
    congr 1 <;> omega
  rwa [e] at w

theorem same (p : Program) (l : j<0)
    (h : ∀r : Int,j+↑(date p)≤r → r<0 → x r=y r) :
    drive p x j=drive p y j := by
  apply route_same Cross.reader (gap p) l
  intro u a b
  apply cross_same b
  intro v c d
  apply Sixteen.Switch.issue_same p d
  intro w e g
  apply Lift.supply_agrees (n:=(-w-613).toNat) _ _ (by omega) g
  intro k m n
  have z : Cross.reader.width=1518 := rfl
  unfold gap at a
  exact h k (by unfold date;omega) n

def command (p : Program) : Command where
  cost := date p
  positive := by unfold date;omega
  state := station p
  tape := drive p
  send := send p
  same := same p

def plain := command []
def key (merge : Bool) := command [.key merge]
def odd := command [.key false,.key false,wide false,wide false]
def even := command [wide true,wide true,wide true,spin 12]
def drop := command [.key true,.key false,wide false,wide false]

theorem plain_cost : plain.cost=18014 := rfl
theorem key_cost (merge : Bool) : (key merge).cost=20103 := rfl
theorem odd_cost : odd.cost=26612 := rfl
theorem even_cost : even.cost=26612 := rfl
theorem drop_cost : drop.cost=26612 := rfl

theorem plain_at (i : Nibble) : plain.state i=
    [13,0,6,12,1,3,10,8,9,15,4,11,2,7,14,5][i.val]! := by decide +revert +kernel
theorem key_at (merge : Bool) (i : Nibble) : (key merge).state i=
    if merge then [7,1,14,6,3,2,12,1,15,4,13,11,0,10,5,8][i.val]!
    else [14,10,15,1,13,9,0,8,4,3,2,5,12,11,7,6][i.val]! := by decide +revert +kernel
theorem odd_at (i : Nibble) : odd.state i=
    [13,8,1,3,10,9,12,15,4,11,2,0,6,14,5,7][i.val]! := by decide +revert +kernel
theorem even_at (i : Nibble) : even.state i=
    [0,1,6,10,13,2,15,9,7,14,11,8,4,12,5,3][i.val]! := by decide +revert +kernel
theorem drop_at (i : Nibble) : drop.state i=
    [5,3,13,7,11,2,6,3,1,4,10,14,12,8,0,15][i.val]! := by decide +revert +kernel

theorem drop_collision (i j : Nibble) :
    drop.state i=drop.state j ↔ i=j ∨ (i=1 ∧ j=7) ∨ (i=7 ∧ j=1) := by
  decide +revert +kernel

end Apex.Bridge
end Rule30.TagRelay
