import Rule30.BobbinRelayRailTwinStageLatchRetime
import Rule30.BobbinRelayRailTwinStageLatchRear
import Rule30.BobbinRelayRailTwinStageLatchPositive

/-!
A live zero loses the accumulated front count and switches both markers
to the dormant form. For a positive rear the extra 23rd pulse comes out
of that count. At the dormant marker the plate preserves the flag and
the cleared rear. Each application needs the stated raw window at its
own reference time. Repeated applications do not follow from a single
copy of that window or even its literal spatial repetition.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x : Tape} {n i j : Nat} {b : Bool}

theorem runClear (hn : 2≤n) (l : 4≤i) (h : State x n i 0 false)
    (w : Window x n 2932 special.testBit) :
    State (passes x 345) (n+2932) 155 0 true := by
  have v := passSpecial h.back w
  exact adjust (frontSpecial hn l h.front w v) (by rw [restBack];exact v) (fun _ => rfl)

theorem runPositive (hn : 2≤n) (h : State x n i (j+1) false) (w : Window x n 2932 record) :
    State (passes x 345) (n+2932) (i+155) j false := by
  apply adjust (FrontLow.active hn h.front w) _ (by simp)
  change At x (n+2932) (train pulse [] 23 ++ train pulse active j)
  rw [←cat,show 23+j=j+1+22 by omega]
  exact passPositive h.back w

theorem step (hn : 2≤n) (l : 4≤i) (h : State (steps x 26) n i j b)
    (w : Window x n 2932 program) :
    State (passes (steps x 26) 345) (n+2932)
      ((if fire j b then 0 else i)+155) (j-1) (b || (j==0)) := by
  have a := select h.back w
  cases b with
  | true =>
    have e := h.valid rfl
    subst j
    exact runSleep hn h a
  | false =>
    cases j with
    | zero => exact runClear hn l h a
    | succ j => exact runPositive hn h a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
