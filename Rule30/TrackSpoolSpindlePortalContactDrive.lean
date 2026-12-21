import Rule30.TrackSpoolSpindlePortalContact

/-!
Equal drive trits force identical motion of an arbitrary finite strip
to their west. The two controlled neighbours are exactly the trit bit
and the OR of its pair. The receiver need not see both atoms separately.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Cadence (Drives Beats)
variable {x y : Row} {j : Int} {k n : Nat} {p : Carry} {u : Trace}

def Aligned (x y : Row) (j : Int) := ∀z,j≤z → z<0 → x z=y z

structure Driven (x : Row) (k : Nat) : Prop where
  beats : Beats x (-1) k
  closed : (Ruler.frame x (15*k) 0 || Ruler.frame x (15*k) 1)=false

theorem Aligned.once (a : Aligned x y j) (s : Drives x (-1) (p::u))
    (t : Drives y (-1) (p::u)) :
    Aligned (Ruler.frame x 1) (Ruler.frame y 1) j := by
  have r := s 0 (by simp)
  have f := t 0 (by simp)
  rw [Ruler.origin,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide] at r f
  intro z h l
  rw [HeadPilot.tick,HeadPilot.tick,Ruler.origin,Ruler.origin,localRule,localRule,a _ h l]
  by_cases g : z= -1
  · rw [g,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,r.2,f.2]
  rw [a _ (by omega) (by omega)]
  by_cases d : z= -2
  · rw [d,show (-2:Int)+2=0 by decide,r.1,f.1]
  rw [a _ (by omega) (by omega)]

theorem Aligned.block (a : Aligned x y j) (s : Drives x (-1) u)
    (t : Drives y (-1) u) :
    Aligned (Ruler.frame x u.length) (Ruler.frame y u.length) j := by
  induction u generalizing x y with
  | nil => rw [List.length_nil,Ruler.origin,Ruler.origin];exact a
  | cons p u ih =>
    rw [List.length_cons,Nat.add_comm,Ruler.add,Ruler.add]
    exact ih (a.once s t) (Drives.drop (u:=[p]) (v:=u) s).2
      (Drives.drop (u:=[p]) (v:=u) t).2

theorem follow (h : Driven x n) (a : Aligned x seed j) (l : k≤n) :
    Aligned (Ruler.frame x (15*k)) (clock.phase k) j := by
  change Aligned _ (Ruler.frame seed (15*k)) _
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,Ruler.origin];exact a
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,Ruler.add]
    exact (ih (by omega)).block (h.beats k l) (wall.repeated k).supplies

theorem Driven.control (h : Driven x n) (l : k≤n) :
    (Ruler.frame x (15*k) 0 || Ruler.frame x (15*k) 1)=decide (k<n) := by
  by_cases w : k<n
  · have g := h.beats k w 0 (by decide)
    rw [Ruler.origin] at g
    rw [decide_eq_true w]
    exact g.2
  rw [decide_eq_false w,show k=n by omega,h.closed]

theorem Driven.issue (h : Driven x n) (l : k≤n)
    (w : Signal.Ready (Ruler.frame x (15*k))) :
    Signal.emitted (Ruler.frame x (15*k))=decide (n=k) := by
  rw [Signal.emitted,HeadPilot.tick,Ruler.origin,show (-1:Int)+1=0 by decide,
    show (-1:Int)+2=1 by decide,localRule,w.2,h.control l]
  by_cases g : k<n
  · simp [g,show n≠k by omega]
  simp [g,show k=n by omega]

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
