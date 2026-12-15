import Rule30.DoubleRelayWatchColumnGate

/-!
Allocate one key and one fixed station per layout. The whole active
bank and two-cell head are unchanged relative to the Watch machine.
The area west of the bank now drives the period-143 receiver.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
open Recurrent

structure Rig where
  w : Nat
  capacity : Nat

namespace Rig

def layout (c : Rig) : Layout := ⟨0,c.w,c.capacity⟩
def age (c : Rig) := c.capacity+13*c.w
def site (c : Rig) := center c.age c.w
def edge (c : Rig) (n : Nat) := c.site-n
def tape (c : Rig) (a : Nat) := OutPort.tape (OutPort.binary a c.w) (target c.age)
def packet (c : Rig) (a : Nat) (q : Bool) : Row := fun i =>
  if i<0 then c.tape a i else if i=0 then q else decide (i=1)
def raw (c : Rig) (a : Nat) (q : Bool) (n : Nat) := Balance.back (c.packet a q) n
def board (c : Rig) (a : Nat) (q : Bool) (n : Nat) : Row :=
  fun j => c.raw a q n (j-c.edge n)

def build (c : Rig) (a : Nat) : Nat → Bool → Row
  | 0,r => c.packet a r
  | n+1,r => Balance.previous (build c a n (!r))

def input (c : Rig) (a y : Nat) (r : Bool) : Row :=
  fun j => c.build a (y+1) r (j-c.edge (y+1))

variable (c : Rig) (a : Nat) (q : Bool) (n : Nat)

theorem armed : OutPort.Armed (c.packet a q) (OutPort.binary a c.w) (target c.age) :=
  ⟨fun _ h => if_pos h,rfl⟩

theorem gate : c.packet a q 0=q := rfl

theorem blank : Balance.Blank (c.packet a q) := by
  intro i hi
  rw [packet,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

private theorem fixed (ds : List OutPort.Digit) (v z : Row) :
    Routing.Op.Pins (OutPort.tape ds v) (22*ds.length) (OutPort.tape ds z) := by
  induction ds with
  | nil => intro i lo hi;simp at lo;omega
  | cons d ds ih =>
    rw [List.length_cons,show 22*(ds.length+1)=22+22*ds.length by omega]
    exact OutPort.loadPins d ih

theorem keep (i : Int) (hi : band c.w≤i) :
    c.packet a q i=c.layout.packet a q i := by
  rw [packet,Layout.packet]
  by_cases e : i<0
  · rw [if_pos e,if_pos e]
    have p := fixed (OutPort.binary a c.w) (target c.age) c.layout.output
    rw [OutPort.length] at p
    exact p i (by unfold band at hi;omega) e
  rw [if_neg e,if_neg e]

theorem preserved (i : Int) (hi : band c.w≤i) :
    c.raw a q n i=c.layout.raw a q n i := by
  apply Balance.reflect (c:=band c.w) (t:=n) ((c.blank a q).back _)
    ((c.layout.blank a q).back _) _ i hi
  intro j hj
  rw [Layout.ticks,show c.layout.beat=1 by rfl,Nat.one_mul,
    (c.blank a q).restore,(c.layout.blank a q).restore]
  exact c.keep a q j hj

theorem rawBlank : Blank (c.raw a q n) := ⟨20,(c.blank a q).back n⟩
theorem boardBlank : Blank (c.board a q n) := (c.rawBlank a q n).shift _

theorem upper (j : Int) (hj : 0≤j) :
    c.raw a q n j=c.layout.packet a (Layout.flip q n) j := by
  rw [preserved _ _ _ _ _ (by unfold band;omega),c.layout.upper _ _ _ j hj,
    Clock.duration (c:=c.layout) rfl]

theorem far (j : Int) (h : c.edge n+1<j) :
    c.board a q n j=false := by
  rw [board,upper _ _ _ _ _ (by omega),Layout.tail _ _ _ _ (by omega)]

theorem bit : c.board a q n (c.edge n)=Layout.flip q n := by
  rw [board,Int.sub_self,upper _ _ _ _ _ (by omega),Layout.gate]

theorem top : c.board a q n (c.edge n+1)=true := by
  rw [board,show c.edge n+1-c.edge n=1 by omega,upper _ _ _ _ _ (by omega)]
  rfl

theorem base : c.board a q 0=place c.age c.w (c.packet a q) := by
  funext i
  rw [board,raw,Balance.back,edge,Int.natCast_zero,Int.sub_zero];rfl

theorem advance (m : Nat) :
    run (c.board a q (n+m)) n=c.board a q m := by
  funext j
  unfold board
  rw [translate]
  have r : Ruler.frame (c.raw a q (n+m)) n=c.raw a q m := (c.blank a q).recover _ _
  have s := congrFun r (j-c.edge m)
  rw [Ruler.frame] at s
  rw [← s];congr 1;unfold edge;omega

theorem reach : run (c.board a q n) n=c.board a q 0 := c.advance _ _ n 0

theorem next : run (c.board a q (n+1)) 1=c.board a q n := by
  rw [Nat.add_comm,c.advance]

theorem compile : c.build a n q=c.raw a (Layout.flip q n) n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [build,ih,Clock.alternate,raw,raw,Balance.back]

theorem form : c.input a n q=c.board a (Layout.flip q (n+1)) (n+1) := by
  unfold input board
  rw [compile]

theorem stepInput :
    run (c.input a (n+1) q) 1=c.input a n (!q) := by
  rw [form,form,Clock.alternate q (n+1),next]

theorem arrival : run (c.input a 0 q) 1=c.board a (!q) 0 := by
  rw [form,next];rfl

theorem fields :
    c.input a n q (c.site-n-1)=q ∧ c.input a n q (c.site-n)=true ∧
    (∀ j, c.site-n<j → c.input a n q j=false) ∧ (c.input a n q c.site=true ↔ n=0) := by
  rw [form]
  have e : c.edge (n+1)=c.site-n-1 := by unfold edge;omega
  have b := c.bit a (Layout.flip q (n+1)) (n+1)
  have g := c.top a (Layout.flip q (n+1)) (n+1)
  have t := c.far a (Layout.flip q (n+1)) (n+1)
  rw [e,Clock.twice] at b
  rw [e,Int.sub_add_cancel] at g
  rw [e,Int.sub_add_cancel] at t
  refine ⟨b,g,t,?_⟩
  by_cases z : n=0
  · simpa [z] using g
  rw [t _ (by omega)]
  simp [z]

end Rig
end Rule30.Two.Feedback.Five.Watch.Window
