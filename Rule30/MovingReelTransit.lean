import Rule30.MovingReelWire

/-! Put the source at distance 2m+10 from the stationary site.
The command sequence has exactly m four-tick strides, with a
physical copy of the real source answer on every one of them. -/
namespace Rule30.MovingReel
open CyclicScan
open ForwardLoom.Braid (view view_run)
open Routing.Op (LeftEq)

def sourceSite (m : Nat) : Int := 2*↑m+10
def relaySite (m : Nat) : Int := 2*↑m+5
def receiveTime (m : Nat) := 19+4*m

structure Wired (x y : Row) (m : Nat) (a : Bool) (s : Register) : Prop where
  west : LeftEq (view x (sourceSite m)) (remote m a y)
  data : s.placed (view x (sourceSite m))

def stroke (x : Row) (m k : Nat) := Twin.after x (11+4*k) (relaySite (m-k))

theorem conductor.more (m : Nat) (y : Row) :
    conductor (m+1) y=hop.load (conductor m y) := rfl

variable {x y : Row} {s : Register} {a : Bool} {m k : Nat}

theorem Wired.answer (g : Wired x y m a s) : run x 4 (sourceSite m)=s.answer := by
  have r := (remote.send (m:=m) (a:=a) (y:=y) g.west g.data).1
  rwa [view_run,view,Int.add_zero] at r

theorem Wired.cross (g : Wired x y m a s) (l : k≤m) :
    LeftEq (stroke x m k) (conductor (m-k) ((arm a).load y)) ∧
      (save s.answer).placed (stroke x m k) := by
  induction k with
  | zero =>
    have r := (remote.send (m:=m) (a:=a) (y:=y) g.west g.data).2
    rw [show view x (sourceSite m)=Twin.after x 0 (sourceSite m) by rfl,Twin.combine,
      Nat.zero_add,show sourceSite m+ -5=relaySite m by unfold sourceSite relaySite;omega] at r
    exact r
  | succ k ih =>
    obtain ⟨q,v⟩ := ih (by omega)
    rw [show m-k=m-(k+1)+1 by omega,conductor.more] at q
    have b := hop.move (y:=conductor (m-(k+1)) ((arm a).load y)) q v
    rw [stroke,Twin.combine,show 11+4*k+4=11+4*(k+1) by omega,
      show relaySite (m-k)+ -2=relaySite (m-(k+1)) by unfold relaySite;omega] at b
    exact b

theorem Wired.literal (g : Wired x y m a s) (l : k≤m) :
    let t := 11+4*k
    let j := relaySite (m-k)
    run x t j=s.answer ∧ run x t (j+1)=true ∧ run x t (j+2)=true := by
  obtain ⟨p,q,r⟩ := Register.cells (g.cross l).2
  simp only [stroke,Twin.after,view,Int.add_zero] at p q r
  refine ⟨p.trans ?_,q,r.trans ?_⟩ <;> cases s.answer <;> decide

theorem Wired.receive (g : Wired x y m a s) :
    LeftEq (run x (receiveTime m)) y ∧
      (nandPins a s.answer).placed (run x (receiveTime m)) := by
  obtain ⟨q,v⟩ := g.cross (Nat.le_refl m)
  rw [Nat.sub_self] at q
  have b := arm.move (a:=a) (y:=y) q v
  rw [stroke,Twin.combine,Nat.sub_self,
    show Twin.after x (11+4*m+8) (relaySite 0+ -5)=run x (receiveTime m) by
      funext i;rw [Twin.after,view,show 11+4*m+8=receiveTime m by unfold receiveTime;omega,
        show relaySite 0+ -5+i=i by unfold relaySite;omega]] at b
  exact b

end Rule30.MovingReel
