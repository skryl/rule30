import Rule30.DoubleRelayBobbinTrackPostTocsinReturn

/-! The lamp at −884 announces the end of an arbitrary number
of identical holding turns. No upper bound on the wait is used. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800

def look (j : Nat) := 17984+17982*j
def blink (x : Row) (j : Nat) := run x (look j) (-884)

variable {x y : Row} {i : Nibble} {a v : Bool} {d : Order} {k : Nat}

theorem low (g : Armed x (issue k y) i) : run x 2 (-884)=false := by
  have s := Beacon.hears (r:=reader) (n:=Apex.distance k) (y:=Apex.supply (carry k y))
    (t:=2) g (far k) (by omega)
  rw [Fixed.tone,if_neg (by omega)] at s
  exact s.trans (by decide +kernel)

theorem high (g : Armed x (issue k y) i) : run x 776 (-884)=true := by
  have s := Beacon.hears (r:=reader) (n:=Apex.distance k) (y:=Apex.supply (carry k y))
    (t:=776) g (far k) (by omega)
  rw [Fixed.tone,if_neg (by omega)] at s
  exact s.trans (by decide +kernel)

theorem leave (h : Armed x (arm a y) i) : blink x 0=true := by
  change run x (Apex.period 6+776) (-884)=_
  rw [run_add]
  cases a
  · change Armed x (issue 6 (issue 1 (issue 3 (back 15 y)))) i at h
    exact high (returned h)
  change Armed x (issue 6 (issue 2 (issue 3 (back 14 y)))) i at h
  exact high (returned h)

theorem still (h : Armed x (wait k (arm a y)) i) : run x 2 (-884)=false := by
  cases k
  · rw [wait,arm] at h
    split at h <;> exact low h
  rw [wait] at h
  exact low h

theorem lamp (h : Armed x (wait k (arm a y)) i) (j : Nat) (l : j≤k) :
    blink x j=decide (j=k) := by
  induction k generalizing x i j with
  | zero =>
    rw [show j=0 by omega]
    exact leave (a:=a) (y:=y) h
  | succ k ih =>
    rw [wait] at h
    cases j with
    | zero =>
      change run x (Apex.period 15+2) (-884)=_
      rw [run_add,still (returned h),decide_eq_false (by omega)]
    | succ j =>
      rw [blink,show look (j+1)=Apex.period 15+look j by unfold look Apex.period;omega,
        run_add,←blink,ih (returned h) j (by omega)]
      simp

theorem waitTest (h : Armed x (order d y) (pending v)) :
    (∀j<d.waits,blink x j=false) ∧ blink x d.waits=true := by
  constructor
  · intro j l
    rw [lamp h _ (by omega),decide_eq_false (by omega)]
  rw [lamp h _ (Nat.le_refl _),decide_eq_true rfl]

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
