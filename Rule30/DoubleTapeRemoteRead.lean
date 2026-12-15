import Rule30.DoubleTapeRemoteWest

/-! Only an eastbound signal leaves the whole detector on stock
forever. An arbitrary prior computation of duration T fits
behind a stock margin linear in T. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Two.Feedback.Five

structure Terminal (x : Row) (T : Nat) (q : Bool) : Prop where
  loaded : LeftEq (run x T) Velocity.arm
  flag : run x T 0=q
  high : run x T 1=true

def index (T : Nat) := 20+T/4
def site (m : Nat) : Int := -65-120*m
def origin (T : Nat) : Int := 10*T+715
def date (T m : Nat) := T+78+820*m

variable {x : Row} {T m t : Nat} {q : Bool} {j : Int}

theorem Terminal.stocked (h : Terminal x T q) (l : j< -2028-25*(T:Int)) :
    x j=stock 0 (j-origin T) := by
  have a (i : Int) (b : i< -2028-(T:Int)-origin T) :
      frame (shift x (origin T)) T i=stock T i := by
    rw [move,shift,frame,Velocity.lower h.loaded h.high _ (by omega),stock,stock]
    apply bit.same
    unfold origin
    omega
  have d := recover_left _ _ _ a (j-origin T) (by omega)
  rwa [shift,Int.sub_add_cancel] at d

theorem Terminal.early (h : Terminal x T q) (large : index T≤m)
    (l : t<T+78) : ¬Seen (run x t) (site m) := by
  intro f
  apply f.absent (v:=10*t-origin T)
  intro k u
  have w : frame (shift x (origin T)) t (k-t-origin T)=
      frame (stock 0) t (k-t-origin T) := by
    apply light_cone
    intro r lo hi
    rw [shift,h.stocked,Int.add_sub_cancel]
    unfold index at large
    unfold site at u
    omega
  rw [move,shift,Int.sub_add_cancel,frame,Int.sub_add_cancel,phase,Nat.zero_add,stock] at w
  exact w.trans (bit.same (by omega))

theorem far (h : Lane .right x 0 (-5)) (l : 0<m) (t : Nat) :
    ¬Seen (run x t) (-120*m) := by
  intro f
  apply f.absent (v:=10*t)
  intro k u
  have r := (h.right (t/10+1)).2 t (by omega) (k-t) (by omega)
  rw [frame,Int.sub_add_cancel,stock] at r
  exact r.trans (bit.same (by omega))

theorem Terminal.lane (h : Terminal x T q) :
    Lane (Velocity.mode q) (Velocity.head (run x T)) 0 (Velocity.loc q) := by
  have v := Velocity.lanes h.loaded h.high
  rwa [h.flag] at v

theorem translated (z : Row) (n : Nat) (k : Int) :
    run (shift z k) n=shift (run z n) k := by
  funext i
  have d := congrFun (move z k n) (i-n)
  simpa [frame,shift,show i-↑n+k+↑n=i+k by omega] using d

theorem late (x : Row) (T m t : Nat) :
    Seen (run x (T+78+t)) (site m) ↔
    Seen (run (Velocity.head (run x T)) t) (-120*m) := by
  rw [run_add,run_add,Velocity.head]
  have r : frame (run x T) 78=shift (run (run x T) 78) 78 := rfl
  rw [r]
  rw [translated,translated]
  unfold Seen
  apply forall_congr'
  intro i
  rw [shift,shift,site,show -120*(m:Int)-60+↑i.val+ -143+78=
    -65-120*(m:Int)-60+↑i.val by omega]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote
