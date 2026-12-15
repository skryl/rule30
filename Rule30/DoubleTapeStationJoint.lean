import Rule30.DoubleTapeStationGuard
import Rule30.TwoFiveJointBranch

/-! The guard is propagated by *every* cascade stage. This lets
the live terminal borrow of a joint zero test load a stationary
marker, for arbitrary digit count, countdown and later script. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Coupled
open Ruler Routing.Op Two.Feedback.Five Receiver.Socket
set_option Elab.async false

def template (k a m : Nat) (y : Row) :=
  FromRay.install (Transfer.template (Joint.low k a) (Joint.digits k a))
    (Transfer.floorRay k) (Joint.time k m) y

def core (k a m n : Nat) (y : Row) :=
  DoubleTape.clear (template k a m y) (Joint.mark k n)

def point (x : Row) (o : Int) (t : Nat) := shift (frame x t) o
def station (x : Row) (o : Int) (t d : Nat) := shift x (o+↑t-↑(8*d:Nat))

variable {x y : Row} {k a m n d : Nat} {s : Script} {p : Bool}

theorem train {ds : List Direction.Cascade.Digit} {j : Int}
    (h : Direction.Cascade.Train x j ds) (g : x (j+1)=true) :
    frame x (8*ds.length) (j-16*ds.length+1)=true := by
  induction ds generalizing j x with
  | nil => simpa [Ruler.origin] using g
  | cons b ds ih =>
    rw [List.length_cons,show 8*(ds.length+1)=8+8*ds.length by omega,add,
        show j-16*↑(ds.length+1:Nat)+1=j-16-16*ds.length+1 by omega]
    exact ih h.2 h.1.run.2.2

theorem guard (f : Joint.Live x k a n) (le : m≤n) :
    frame x (Joint.time k m) (Transfer.floorRay k+1)=true := by
  obtain ⟨_,_,_,_,_,_,g,h⟩ := Transfer.Active.foreground f le
  have v := train h g
  rw [Joint.length] at v
  rw [Joint.time,Joint.relay,add x _ (8*k),add x _ 5930]
  exact v

theorem live (k a m n : Nat) (y : Row) : Joint.Live (core k a m n y) k a n := by
  constructor
  · rw [Joint.length]
    apply Transfer.mark
    intro i hi
    rw [template,FromRay.high _ _ _ _ _ (by unfold Transfer.floorRay;omega),
      Transfer.template.top _ _ _ hi]
  intro i lo hi
  rw [Joint.length] at lo
  rw [core,DoubleTape.clear,if_neg (by rw [Joint.shape];omega),template,
      FromRay.high _ _ _ _ _ lo]

theorem common (k a m n b : Nat) (y : Row) (i : Int) (hi : i<201) :
    core k a m n y i=core k a m b y i := by
  rw [core,core,DoubleTape.clear,DoubleTape.clear,
      if_neg (by rw [Joint.shape];omega),if_neg (by rw [Joint.shape];omega)]

theorem supplied (le : m≤n) :
    LeftEq (point (core k a m n y) (Transfer.floorRay k) (Joint.time k m)) y := by
  let b := m+2*Joint.time k m+1
  have far : 2*Joint.time k m≤Transfer.scale k*b :=
    Nat.le_trans (by unfold b;omega) (Joint.scaled k b)
  intro j hi
  have lo : j+Transfer.floorRay k<Transfer.floorRay k := by omega
  rw [point,shift,Joint.safe (live k a m n y) (live k a m b y) le
    (by unfold b;omega) (common _ _ _ _ _ _) _ lo]
  have eq : frame (core k a m b y) (Joint.time k m) (j+Transfer.floorRay k)=
      frame (template k a m y) (Joint.time k m) (j+Transfer.floorRay k) := by
    apply light_cone
    intro i _ top
    exact if_neg (by rw [Joint.shape];unfold Transfer.floorRay at top;omega :
      i≠Joint.mark k b)
  rw [eq,template,FromRay.low _ _ _ _ _ lo,Int.add_sub_cancel]

theorem station.position (x : Row) (o : Int) (t d u : Nat) :
    run (station x o t d) u = shift (frame x u) (o+↑t-↑(8*d:Nat)-↑u) := by
  funext j
  rw [station,show run (shift x (o+↑t-↑(8*d:Nat))) u j=
      frame (shift x (o+↑t-↑(8*d:Nat))) u (j-↑u) by rw [frame,Int.sub_add_cancel],
      move,shift,shift]
  congr 1
  omega

theorem station.arrive (x : Row) (o : Int) (t d : Nat) :
    run (station x o t d) t=Port.focus (point x o t) d := by
  rw [station.position]
  funext i
  rw [Port.focus,point,shift,shift,shift]
  congr 1
  omega

def board (k a m n d : Nat) (p : Bool) (s : Script) :=
  station (core k a m n (Port.arm d p s)) (Transfer.floorRay k) (Joint.time k m) d

def date (k m d : Nat) := Joint.time k m+Port.wait d

theorem receive (small : a<4^(k+1)) (le : m≤n) (wide : d=83 ∨ 608≤d) :
    Live (run (board k a m n d p s) (date k m d)) s 0 (Port.act p (Joint.flag a m n)) := by
  let z := core k a m n (Port.arm d p s)
  have f := live k a m n (Port.arm d p s)
  have r : Port.Ready (point z (Transfer.floorRay k) (Joint.time k m)) d p s := by
    refine ⟨supplied le,?_,wide⟩
    rw [point,shift,Int.add_comm]
    exact guard f le
  have eq : point z (Transfer.floorRay k) (Joint.time k m) 0=Joint.flag a m n := by
    rw [point,shift,Int.zero_add]
    exact Joint.result f small le
  rw [board,date,run_add,station.arrive,←eq]
  exact r.live

theorem signal (small : a<4^(k+1)) (le : m≤n) (wide : d=83 ∨ 608≤d) (t : Nat) :
    alarm.fires (run (board k a m n d false high) (date k m d+t)) ↔
      ∃ i, t=606*i+(if m=n ∧ a=0 then 0 else 303) := by
  rw [run_add,(receive small le wide).count]
  by_cases e : m=n <;> by_cases f : a=0 <;> simp [Port.act,offset,Joint.flag,e,f]

theorem zero (a n t : Nat) :
    alarm.fires (run (board (Joint.width a) a 0 n 83 false high)
      (date (Joint.width a) 0 83+t)) ↔
      ∃ i, t=606*i+(if n=0 ∧ a=0 then 0 else 303) := by
  simpa only [eq_comm (a:=(0:Nat)) (b:=n)] using
    (signal (Joint.width_ok a) (Nat.zero_le n) (Or.inl rfl) t)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Coupled
