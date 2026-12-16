import Rule30.CouplerFreshSpeedClock
import Rule30.CouplerFreshAddress

/-! The scheduled pair supplies two literal cells, followed by
an arbitrary gate on the same data. A deep input may supply the
first member of the pair independently of its eastern suffix. -/
namespace Rule30.Coupler.Fresh.Speed
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {m n k r s t u : Nat} {a b c d e f v : Bool}
variable {h : Hop} {cs ds : List Hop}

open Archive (horizon)
open Archive.Socket (mount)
open MovingReel.March.Fifo (Gate)

def emit (n : Nat) (f : Gate) (p : Row) := tape (program n) (route (Duo.gate f) p)

def Sent (z : Row) (n : Nat) (f : Gate) (p : Row) (a b : Bool) :=
  run z (39*n+26) (-18*(n:Int)-1)=a ∧
  run z (39*n+52) (-18*(n:Int)-14)=b ∧
  West (aim z (39*n+130) (18*n+65)) p ∧
  Has (aim z (39*n+130) (18*n+65)) (live b (f a b))

variable {op : Gate} {D : Data}

theorem send (g : 36≤n) (w : West z (emit n op p)) (l : Has z (live a b)) :
    Sent z n op p a b := by
  have q := delay g w l
  obtain ⟨j,k,r⟩ := Duo.active q.1 q.2
  rw [Fifo.lane,aim,view_run,view,←run_add,
    show -(↑(18*n:Nat):Int)+(position 1+12)= -18*(n:Int)-1 by unfold position;omega] at j
  rw [Fifo.lane,aim,view_run,view,←run_add,
    show -(↑(18*n:Nat):Int)+(position 2+12)= -18*(n:Int)-14 by unfold position;omega] at k
  have e : station (aim z (39*n) (18*n)) 5=aim z (39*n+130) (18*n+65) := by
    rw [later]
    rfl
  rw [e] at r
  exact ⟨j,k,r⟩

theorem deliver (g : 36≤2*k+m)
    (w : West (aim z (39*k) (18*k)) (emit (2*k+m) op p))
    (l : Has (aim z (39*k) (18*k)) (live a b)) :
    Sent z (3*k+m) op p a b := by
  have d := send g w l
  rw [Sent,aim,view_run,view,view_run,view,←run_add,←run_add] at d
  rw [show 39*k+(39*(2*k+m)+26)=39*(3*k+m)+26 by omega,
    show 39*k+(39*(2*k+m)+52)=39*(3*k+m)+52 by omega,
    show -(↑(18*k:Nat):Int)+(-18*↑(2*k+m:Nat)-1)= -18*↑(3*k+m:Nat)-1 by omega,
    show -(↑(18*k:Nat):Int)+(-18*↑(2*k+m:Nat)-14)= -18*↑(3*k+m:Nat)-14 by omega] at d
  have e : aim (view (run z (39*k)) (-↑(18*k:Nat))) (39*(2*k+m)+130) (18*(2*k+m)+65)=
      aim z (39*(3*k+m)+130) (18*(3*k+m)+65) := by
    rw [←show aim z (39*k) (18*k)=view (run z (39*k)) (-↑(18*k:Nat)) from rfl,←later,
      show 39*k+(39*(2*k+m)+130)=39*(3*k+m)+130 by omega,
      show 18*k+(18*(2*k+m)+65)=18*(3*k+m)+65 by omega]
  rw [e] at d
  exact d

def deck (n : Nat) (op : Gate) (x p : Row) (k t : Nat) (v : Bool) :=
  feeder x (reader true v (emit n op p) (atAge x k) t) k

theorem distant (a : Active x D) (w k : Nat) :
    ∃y J t v,50+26*k+w≤J ∧ J<26*k+t ∧ t≤horizon (-1) (2^(50+26*k+w)) ∧
      ∀n, 36≤n → ∀op p z, Before z (deck n op y p k t v) J →
        Prepared z D k ∧ sense z k t=(z J ^^ v) ∧
        let u := aim (atAge z k) (t+78) 60
        Has u (live (z J) (!v)) ∧ Sent u n op p (z J) (!v) := by
  obtain ⟨y,J,t,v,h,l,o,b,q⟩ := arbitrary a w k
  refine ⟨y,J,t,v,l,o,b,?_⟩
  intro n g op p z r
  have e := prep r (by omega)
  obtain ⟨s,m⟩ := q _ e.1
  have d := rewrite (c:=true) (d:=v) (p:=emit n op p) s
  have f : run (atAge (mount y z) k) t (-1)=(z J ^^ v) := by
    rw [←sense,m,mount,if_neg (by omega)]
  rw [f,show first true v (z J ^^ v)=z J by cases v <;> cases z J <;> decide,
    show second true v=(!v) by cases v <;> decide] at d
  refine ⟨holds r (by omega) (by omega) h,?_,?_⟩
  · rw [sense,e.2.2,reader,openEast s (by omega) (by omega)]
    exact f
  rw [e.2.2]
  exact ⟨d.2,send g d.1 d.2⟩

end Rule30.Coupler.Fresh.Speed
