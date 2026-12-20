import Rule30.LampStopCarrier29SelectTable

/-! A passed-through raw address controls which entry is used in the second table. -/
namespace Rule30.LampStop.Carrier29.Rearm.Select
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def relay (a b : Table) := join a.code (join (basic (.add false)) b.code)
def received (x : Row) := frame x 2581
def flagAt (x : Row) (n : Nat) := frame (received x) 156 (-↑(n+3566+230:Nat))
def flip (x : Row) (n : Nat) := Edit.raised (received x) (n+3566)

theorem relay_run {x : Row} {n k : Nat} {s : Tape} {a b : Table}
    (q : Machine x n k ((relay a b).install s)) :
    flagAt x n=a.lookup k ∧
    Machine (frame x 5650) (n+7847) (b.lookup (flagAt x n).toNat).toNat s := by
  have h : Machine (received x) (n+3566) (a.lookup k).toNat
      ((Op.add false).slot (b.code.install s)) := a.next q
  have e : flagAt x n=a.lookup k := by
    rw [flagAt,h.flag]
    cases a.lookup k <;> rfl
  refine ⟨e,?_⟩
  rw [e]
  have g : Machine (frame (received x) 488) (n+3566+715)
      (a.lookup k).toNat (b.code.install s) := h.step
  have j := b.next g
  rw [received,←Ruler.add,←Ruler.add,show n+3566+715+3566=n+7847 by omega] at j
  exact j

theorem reverse {x : Row} {n k : Nat} {s : Tape} {a b : Table}
    (q : Machine x n k ((relay a b).install s)) (l : a.lookup k=false) :
    flagAt x n=false ∧
    Machine (frame x 5650) (n+7847) b.zero.toNat s ∧
    Machine (frame (flip x n) 2913) (n+7847) b.one.toNat s := by
  have h : Machine (received x) (n+3566) (a.lookup k).toNat
      ((Op.add false).slot (b.code.install s)) := a.next q
  rw [l] at h
  obtain ⟨u,v⟩ := relay_run q
  rw [l] at u
  rw [u] at v
  refine ⟨u,v,?_⟩
  have g := b.next (Machine.changed h)
  rw [←Ruler.add,show n+3566+715+3566=n+7847 by omega] at g
  exact g

def atFirst (w : List Bool) (a b : Table) (v : Word) :=
  frame (row w (join (relay a b) v)) (Fan.base w)

theorem physical (w : List Bool) (a b : Table) (v : Word) (l : a.lookup (w.count true)=false) :
    let x := atFirst w a b v
    let n := port w
    flagAt x n=false ∧
    (∀j,flip x n j=(if j= -↑(n+3566+230:Nat) then true else frame (received x) 156 j)) ∧
    Arrival (frame x (5650+v.time)) (n+7847+v.size) 0 (29*v.action b.zero.toNat) ∧
    Arrival (frame (flip x n) (2913+v.time)) (n+7847+v.size) 0 (29*v.action b.one.toNat) := by
  let r := (relay a b).install (v.install fun _ => false)
  let y := frame (arm w r) (Fan.base w)
  let n := port w
  have h : Machine y n (w.count true) ((relay a b).install (v.install fun _ => false)) :=
    arm_read w _
  have e : ∀j≥(1:Int)-↑(n+7847+v.size:Nat),atFirst w a b v j=y j := by
    apply Ruler.same
    intro j g
    apply if_neg
    change ¬j≤-↑(n+(a.code.size+(715+b.code.size)+v.size):Nat)
    rw [a.geometry.1,b.geometry.1]
    omega
  obtain ⟨u,f,g⟩ := reverse h l
  dsimp only
  refine ⟨?_,fun _ => rfl,?_,?_⟩
  · unfold flagAt received
    rw [←Ruler.add,Ruler.same e _ _ (by unfold n;omega),Ruler.add]
    exact u
  · rw [Ruler.add]
    exact Meter.same (v.run f).live (Ruler.same (Ruler.same e _) _)
  rw [Ruler.add]
  apply Meter.same (v.run g).live
  apply Ruler.same
  apply Ruler.same
  intro j g
  unfold flip Edit.raised Quad.Pulse.Beat.Toggle.Meet.force received
  rw [Ruler.same (Ruler.same e _) _ j g]

end Rule30.LampStop.Carrier29.Rearm.Select
