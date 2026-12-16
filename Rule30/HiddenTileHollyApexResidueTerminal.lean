import Rule30.HiddenTileHollyApexResidueCode
import Rule30.TagRelayApexSelvedgeWideCode

/-! The final instruction first collapses all sixteen possibilities to
a shared ten-cell context and one live cell. The remaining 569 ticks
feed that cell to the stationary receiver. -/
namespace Rule30.TagRelay.Apex.Bank.Residue
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Rule30.TagRelay.Sixteen.Switch (Program ticks execute eval distance)
set_option maxRecDepth 7000
set_option maxHeartbeats 5000000

variable {x y : Row} {i : Nibble} {j : Int} {b : Bool}

def pad : Program := [.spin 256]
def output (b : Bool) := Lift.arrive (Sextet.Pin.phase b)
def branch (x y : Row) (b : Bool) :=
  Stored (view x 235) (Sextet.Pin.port (Lift.supply y)) 11 (Sextet.Pin.code 1 b)
def control (y : Row) := Cross.issue 3216 (Rule30.TagRelay.Sixteen.Switch.issue pad
  (decoder (Sextet.Pin.port (Lift.supply y))))

theorem stable (i : Nibble) : eval pad i=i := by decide +revert +kernel

theorem contact (g : Ready x (control y) i) : branch (run x 39537) y (vote i) := by
  have h := Cross.arrived (n:=3216) (y:=Rule30.TagRelay.Sixteen.Switch.issue pad
    (decoder (Sextet.Pin.port (Lift.supply y)))) g (by decide)
  have m := execute pad h
  rw [stable] at m
  have z := land (i:=i) m
  have e : view (run (view (run (view (run x (3581+10*3216)) (↑(3216:Nat)-1229))
      (ticks pad)) (-↑(Rule30.TagRelay.Sixteen.Switch.distance pad))) 468) (-216)=view (run x 39537) 235 := by
    funext k
    rw [show ticks pad=3328 by rfl,show Rule30.TagRelay.Sixteen.Switch.distance pad=1536 by rfl,
      Fir.view_run,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view,view]
    congr 1 <;> omega
  rwa [e] at z

theorem returns (g : branch x y b) : Ready (run x 569) y (output b) := by
  have z := Lift.landed (Sextet.Pin.transfer g)
  have e : view (run (view (run (view x 235) 126) (-65)) 443) (-170)=run x 569 := by
    funext k
    rw [Fir.view_run,Fir.view_run,Fir.view_run,←run_add,view,view,view,
      show (235:Int)+(-65+(-170+k))=k by omega]
  rwa [e] at z

theorem branch.site (g : branch x y b) : x 245=b := by
  have h := g.word 10 (by decide)
  rw [view] at h
  exact h.symm.trans ((by decide +kernel : ∀p,(Sextet.Pin.code 1 p).testBit 10=p) b)

theorem branch.force (g : branch x y b) (p : Bool) : branch (Sextet.Pin.set x p) y p := by
  constructor
  · intro k l
    rw [view,Sextet.Pin.set,if_neg (by omega)]
    exact g.base _ l
  intro k l
  rw [view,Sextet.Pin.set]
  split
  · rw [show k=10 by omega]
    exact (by decide +kernel : ∀q,(Sextet.Pin.code 1 q).testBit 10=q) p
  have h : ∀q s,∀r : Fin 10,
      (Sextet.Pin.code 1 q).testBit r.val=(Sextet.Pin.code 1 s).testBit r.val := by decide +kernel
  exact (h p b ⟨k,by omega⟩).trans (g.word k l)

private theorem crossSame (_l : j<0)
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

theorem same (l : j<0) (h : ∀r : Int,j+↑(40106:Nat)≤r → r<0 → x r=y r) :
    control x j=control y j := by
  apply route_same Cross.reader 3216 l
  intro u a b
  apply crossSame b
  intro v c d
  apply Rule30.TagRelay.Sixteen.Switch.issue_same pad d
  intro w e g
  apply Direct.agrees (n:=(-w-684).toNat) _ _ _ _ _ w (by omega) g
  intro q f i1
  apply Direct.agrees (n:=(-q-191).toNat) _ _ _ _ _ q (by omega) i1
  intro m s i2
  apply Lift.supply_agrees (n:=(-m-613).toNat) _ _ (by omega) i2
  intro k p i3
  have hw : Cross.reader.width=1518 := rfl
  have wt : ticks pad=3328 := rfl
  have wd : Rule30.TagRelay.Sixteen.Switch.distance pad=1536 := rfl
  exact h k (by omega) i3

def terminal : Command where
  cost := 40106
  positive := by decide
  state i := output (vote i)
  tape := control
  send := by
    intro x y i h
    have z := returns (contact h)
    rwa [←run_add] at z
  same := same

theorem terminalFits : Beacon.Long.Fits 42 terminal := by
  intro x y i g
  change Ready x (control y) i at g
  change Beacon.Long.Frame 42 x 40106 i
  rw [control,Cross.issue] at g
  exact Beacon.Long.standard g (by decide) (by decide) (by decide) (by decide)

end Rule30.TagRelay.Apex.Bank.Residue
