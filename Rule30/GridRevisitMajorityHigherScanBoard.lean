import Rule30.GridRevisitMajorityHigherScanRead
import Rule30.SelectorWeightedTimer

/-!
Finite physical board with one input cell per weight, one initial marker bit, and common blank exteriors. The sweep follows the actual arrival and issues one pair per tick moving west.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Sweep.Patch
open Field.Crystal
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

variable {i j k l m : Nat} {w : List Nat} {a c : Tape}

def radius (l : Nat) := 783+13+l
def extent (w : List Nat) (l : Nat) := Selector.Weighted.cut (weights 0 w)+radius l
def board (w : List Nat) (l : Nat) (a : Tape) :=
  Selector.Weighted.finite (weights 0 w) a setup (radius l)
def arm (w : List Nat) (a : Tape) := steps (reference 0 w a) (Lever.beginAt 0 w)
def arrival (w : List Nat) (a : Tape) := Lever.beginAt 0 w+beginAt (value w a)
def due (w : List Nat) (a : Tape) (j : Nat) := arrival w a+tick j
def see (w : List Nat) (l : Nat) (a : Tape) (j : Nat) :=
  Rule30.run (board w l a) (due w a j) (↑(due w a j)-↑(ray (port 0 w) j))

theorem ready (w : List Nat) (a : Tape) : Ready (arm w a) (port 0 w) (value w a) (a 0) := by
  obtain ⟨h,u⟩ := Selector.Weighted.prepared (weights 0 w) a setup
  obtain ⟨e,f⟩ := Digit.launch (q:=.low) (i:=Selector.Weighted.total (weights 0 w) a)
    (s:=load empty) (by unfold Selector.Weighted.cut;omega) h u
  rw [weighted,Digit.bit,show power 0 (value w a)=value w a by simp [power],
      show (4*value w a+(a 0).toNat)/4=value w a by cases a 0 <;> simp <;> omega,
      show decide ((4*value w a+(a 0).toNat)%2=1)=a 0 by cases a 0 <;> simp <;> omega] at e
  rw [←steps_add] at e f
  exact ⟨by unfold port;omega,e,f⟩

theorem fixed (w : List Nat) (l : Nat) (p : Int) :
    Selector.Wire (Selector.Weighted.wire (weights 0 w) p) (fun a => board w l a p) :=
  Selector.Weighted.fixedWire _ _ _ _

theorem raw (w : List Nat) (l : Nat) (a : Tape) (h : j<w.length+1) :
    board w l a (Selector.Weighted.site (weights 0 w) j)=a j :=
  Selector.Weighted.input _ _ _ _ (by simpa [weights] using h)

theorem exterior (w : List Nat) (l : Nat) (a : Tape) (p : Int)
    (h : p< -↑(extent w l) ∨ 0<p) : board w l a p=false :=
  Selector.Weighted.blank _ _ _ _ h

theorem tap (w : List Nat) (a : Tape) (h : j≤l) :
    see w l a j=sample (arm w a) (port 0 w) (value w a) j := by
  rw [see,board,Selector.Weighted.tap _ _ _ _ _ (by unfold port ray radius;omega),
      sample,arm,reference,←steps_add,due,arrival,Nat.add_assoc]

theorem deadline (w : List Nat) (a : Tape) (h : j≤l) :
    due w a j≤Lever.beginAt 0 w+48*w.sum+105+l/2 := by
  have u : value w a≤w.sum := Selector.Weighted.Timer.limited w (drop a 1)
  unfold due arrival Sweep.beginAt tick
  omega

theorem quiet (w : List Nat) (l : Nat) (a : Tape) (h : value w a=0) :
    ∀j≤l,see w l a j=(!a 0) := by
  have r := ready w a
  intro j hj
  rw [tap _ _ hj]
  exact (zero r.floor r.arrival r.memory).mpr h j

theorem first (w : List Nat) (a : Tape) (h : value w a=power k (2*m+1)) (e : index k≤l) :
    (∀j<index k,see w l a j=(!a 0)) ∧ see w l a (index k)=a 0 := by
  have r := ready w a
  rw [h] at r
  obtain ⟨p,q⟩ := Sweep.first r.floor r.arrival r.memory
  refine ⟨fun j g => ?_,?_⟩
  · rw [tap _ _ (by omega),h]
    exact p j g
  rw [tap _ _ e,h]
  exact q

theorem limit (w : List Nat) (a : Tape) (h : value w a=power k (2*m+1)) :
    index k<96*w.sum := by
  have z := Dial.bound source k
  rw [Dial.edge,show source.word.length=48 from rfl] at z
  have e : value w a≤w.sum := Selector.Weighted.Timer.limited w (drop a 1)
  rw [h,power,Nat.mul_succ] at e
  have d : 0<2^k := Nat.pow_pos (by decide)
  unfold index
  omega

theorem detect (w : List Nat) (a : Tape) :
    (∃j<96*w.sum,see w (96*w.sum) a j=a 0) ↔ 0<value w a := by
  constructor
  · rintro ⟨j,h,e⟩
    by_cases z : value w a=0
    · rw [quiet w _ a z j (by omega)] at e
      cases a 0 <;> simp_all
    omega
  intro z
  obtain ⟨k,m,p⟩ := split _ z
  have q := limit w a p
  exact ⟨_,q,(first w a p (Nat.le_of_lt q)).2⟩

theorem compare (w : List Nat) (a c : Tape) (h : a 0=c 0) (e : index k≤l) :
    (∀r<k,see w l a (index r)=see w l c (index r)) ↔
    value w a%2^k=value w c%2^k := by
  have u := ready w c
  rw [←h] at u
  rw [←read (ready w a) u]
  have f (r : Nat) (hr : r<k) : index r≤l := Nat.le_trans
    (Nat.le_of_lt (Dial.monotone source hr)) e
  exact ⟨fun p r hr => by rw [←tap _ _ (f r hr),←tap _ _ (f r hr),p r hr],
    fun p r hr => by rw [tap _ _ (f r hr),tap _ _ (f r hr),p r hr]⟩

theorem size (w : List Nat) (l : Nat) :
    extent w l=2236+534*w.length+608*w.sum+l ∧
    Lever.beginAt 0 w=1438+360*w.length+384*w.sum := by
  have cost : Selector.Weighted.width (w.map (4 * ·))=232+534*w.length+608*w.sum ∧
      Selector.Weighted.cost (w.map (4 * ·))=13+30*w.length+32*w.sum := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons m w ih =>
      rw [List.map_cons,Selector.Weighted.width,Selector.Weighted.cost,ih.1,ih.2,
        List.length_cons,List.sum_cons,Selector.Weighted.lane,Selector.Weighted.wait]
      omega
  unfold extent radius Lever.beginAt Selector.Weighted.cut Selector.Weighted.ticks
    Selector.Weighted.ray Selector.Weighted.date Selector.Weighted.base weights
  rw [Selector.Weighted.width,Selector.Weighted.cost,show 4*2^0=4 from rfl,
    cost.1,cost.2,Selector.Weighted.lane,Selector.Weighted.wait]
  omega

theorem linear (w : List Nat) (a : Tape) (h : j≤96*w.sum) :
    extent w (96*w.sum)=2236+534*w.length+704*w.sum ∧
    due w a j≤1543+360*w.length+480*w.sum := by
  have g := size w (96*w.sum)
  have u := deadline w a h
  omega

end Higher.Lever.Sweep.Patch

end Rule30.Grid.Revisit.Majority
