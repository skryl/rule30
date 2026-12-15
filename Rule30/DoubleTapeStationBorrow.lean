import Rule30.DoubleTapeStationRepeat
import Rule30.DoubleTapeStationJoint

/-! A single row and one fixed detector for conditional subtraction
of arbitrary width. At any selected opening the joint zero condition
is latched indefinitely. The pulse theorem is bidirectional and
covers every tick starting at time zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Coupled
open Ruler Routing.Op Two.Feedback.Five Receiver.Socket
set_option Elab.async false

def supply (d : Nat) (p : Bool) := Port.plug d p Phase.wire
def latch (k a m n d : Nat) (p : Bool) :=
  station (core k a m n (supply d p)) (Transfer.floorRay k) (Joint.time k m) d

def Terminal (x : Row) (t d : Nat) (p q : Bool) :=
  ∃ y : Row, Port.Wired y d p Phase.wire ∧ run x t=Port.focus y d ∧ y 0=q

variable {x y : Row} {k a m n d t : Nat} {p q : Bool}

theorem Terminal.clock (h : Terminal x t d p q) (wide : Port.depth t≤d) (v : Nat) :
    alarm.fires (run x v) ↔ p≠q ∧ ∃ i, v=t+Port.wait d+606*i := by
  obtain ⟨y,f,w,rfl⟩ := h
  exact f.clock w (by unfold Port.depth at wide;omega) v

theorem Terminal.active (h : Terminal x t d p q) :
    Phase.Active (run x (t+Port.wait d)) false (Port.act p q) := by
  obtain ⟨y,f,w,rfl⟩ := h
  exact f.active w

theorem Terminal.input (h : Terminal x t d p q) (w : Nat) :
    let z := run x t
    let changed := Recurrent.toggle z (8*d)
    z (8*d)=q ∧ z (8*d+1)=true ∧
      (alarm.fires (run changed w) ↔ p=q ∧ ∃ i, w=Port.wait d+606*i) := by
  obtain ⟨y,f,e,rfl⟩ := h
  exact f.input e w

theorem Terminal.header (h : Terminal x t d p q) (v : Bool) (w : Nat) :
    let z := run x (t+8*d)
    z (-7)=p ∧ z 0=q ∧
      (alarm.fires (run (Port.edit z v) w) ↔ v≠q ∧ ∃ i, w=303+606*i) := by
  obtain ⟨y,f,e,rfl⟩ := h
  exact f.header e v w

theorem Terminal.ofPoint {o : Int} (f : LeftEq (point x o t) (supply d p))
    (g : frame x t (o+1)=true) (b : frame x t o=q) (wide : d=83 ∨ 608≤d) :
    Terminal (station x o t d) t d p q := by
  refine ⟨point x o t,⟨f,?_,wide⟩,station.arrive _ _ _ _,?_⟩
  · rw [point,shift,Int.add_comm,g]
  rw [point,shift,Int.zero_add,b]

theorem terminal (small : a<4^(k+1)) (le : m≤n) (wide : d=83 ∨ 608≤d) :
    Terminal (latch k a m n d p) (Joint.time k m) d p (Joint.flag a m n) :=
  Terminal.ofPoint (supplied le) (guard (live _ _ _ _ _) le)
    (Joint.result (live _ _ _ _ _) small le) wide

theorem latched (small : a<4^(k+1)) (le : m≤n) (wide : d=83 ∨ 608≤d) :
    Pulse.eventuallyRepeats (latch k a m n d p) ∧
    Phase.Active (run (latch k a m n d p) (date k m d)) false (Port.act p (Joint.flag a m n)) := by
  have h := (terminal (p:=p) small le wide).active
  exact ⟨h.source,h⟩

theorem pulse (small : a<4^(k+1)) (le : m≤n) (wide : Port.depth (Joint.time k m)≤d)
    (v : Nat) :
    alarm.fires (run (latch k a m n d false) v) ↔
    m=n ∧ a=0 ∧ ∃ i, v=date k m d+606*i := by
  have h := terminal (p:=false) small le (Or.inr (by unfold Port.depth at wide;omega : 608≤d))
  rw [h.clock wide]
  simp [date,Joint.flag,and_assoc]

def check (a n : Nat) :=
  latch (Joint.width a) a 0 n (Port.depth (Joint.time (Joint.width a) 0)) false

def first (a : Nat) :=
  date (Joint.width a) 0 (Port.depth (Joint.time (Joint.width a) 0))

theorem allTime (a n t : Nat) :
    alarm.fires (run (check a n) t) ↔ a=0 ∧ n=0 ∧ ∃ i, t=first a+606*i := by
  rw [check,pulse (Joint.width_ok a) (Nat.zero_le _) (Nat.le_refl _)]
  exact ⟨fun ⟨u,v,w⟩ => ⟨v,u.symm,w⟩,fun ⟨u,v,w⟩ => ⟨v.symm,u,w⟩⟩

theorem preserved (a n b : Nat) (j : Int) :
    let k := Joint.width a
    let d := Port.depth (Joint.time k 0)
    let origin := Transfer.floorRay k+↑(Joint.time k 0)-↑(8*d:Nat)
    j+origin≠Joint.mark k n → j+origin≠Joint.mark k b → check a n j=check a b j := by
  dsimp only
  intro f g
  rw [check,check,latch,latch,station,station,shift,shift,core,core,
    DoubleTape.clear,DoubleTape.clear,if_neg f,if_neg g]

theorem arithmetic (small : a<4^(k+1)) {i : Nat} (le : i≤n) (m d : Nat) (p : Bool) :
    let t := Joint.start k i
    let o := Transfer.floorRay k+↑(Joint.time k m)-↑(8*d:Nat)
    let z := shift (run (latch k a m n d p) t) (↑t-o)
    Direction.Cascade.mirrored (Transfer.closing z k) (k+1)+(decide (i=n)).toNat=
      a+4^(k+1)*(Transfer.overflow z k).toNat ∧
    Transfer.overflow z k=Joint.flag a i n := by
  dsimp only
  rw [latch,station.position,
    show ∀ (x : Row) (j o : Int), shift (shift x (j-o)) (o-j)=x from
      fun x j o => by funext u;rw [shift,shift,show u+(o-j)+(j-o)=u by omega]]
  exact Joint.subtract (live _ _ _ _ _) small le

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Coupled
