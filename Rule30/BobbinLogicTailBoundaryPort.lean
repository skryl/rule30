import Rule30.BobbinLogicTailBoundaryMeter

/-! A conditional port contract. Supply is required for the FIFO wires,
ten-bit delay and meter stock at each cut. The pulse count, both probes,
the tenth-low latch, and the first-report theorem follow from those wires.
This contract does not construct the supply or a stationary alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort
open HiddenTile.Ivy.Fifo (Word)
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
open RingScan (steps steps_add)
set_option Elab.async false
set_option maxHeartbeats 3000000

structure Port where
  cells : RingScan.Tape
  ray : Nat
  front : Digit
  pc : PC
  delayed : Word
  data : Word

def flag (x : Port) := Meter.probe x.cells x.ray
def reports (x : Port) : Bool :=
  decide (x.pc=2 ∧ flag x=true ∧ x.front≠1 ∧ x.data.head?=some true)
def observe (x : Port) : Machine := (⟨x.front,age x.delayed,x.pc⟩,x.data)

structure Healthy (x : Port) : Prop where
  room : 2≤x.ray
  span : x.delayed.length=10
  count : ∃p,Meter.State x.cells x.ray (x.delayed.count true) p

/-- A one-bit port. Only the delayed outgoing bit, the new incoming bit,
and the raw meter probe control the low insertion. The required stock
may depend on the two bits. All records have the same field dimensions. -/
def Link (x y : Port) : Prop :=
  y.cells=steps x.cells 1212 ∧ y.ray=x.ray+1854 ∧ y.front=x.front+1 ∧
  ∃a b u w s,
    x.delayed=a::u ∧ x.data=b::w ∧
    drop x.cells x.ray=(key a b).load s ∧
    y.delayed=u++[b] ∧
    y.pc=(if a && flag y then x.pc+1 else x.pc) ∧
    y.data=w++(if b then birth x.front else if a && flag y then lows (delta x.pc) else [])

theorem next {x y : Port} (h : Healthy x) (d : Link x y) (o : Meter.Open y.cells y.ray) :
    Healthy y ∧ observe y=tick (observe x) := by
  obtain ⟨r,l,⟨p,k⟩⟩ := h
  obtain ⟨g,m,f,a,b,u,w,s,e,v,z,i,j,t⟩ := d
  rw [e] at l k
  have q : u.length=9 := by simp at l;omega
  rw [g,m] at o
  obtain ⟨y',_,_,c⟩ := contact r q k z o
  have gate : (a && flag y)=edge (age (a::u)) b := by rw [flag,g,m,c]
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · simp [i,q]
  · rw [g,m,i]
    exact ⟨_,y'⟩
  · rw [gate] at j t
    simp only [observe,e,i,v,t,f,j,tick,advance,emit,update a b u q]

theorem localProbe {x : Port} (h : Healthy x) (o : Meter.Open x.cells x.ray) :
    flag x=decide (age x.delayed=10) ∧ reports x=alarm (observe x) := by
  obtain ⟨r,l,⟨_,e⟩⟩ := h
  have f : flag x=decide (age x.delayed=10) := by
    simp only [flag,e.zero r o,full x.delayed l]
  exact ⟨f,by simp [reports,f,alarm,observe]⟩

structure Supply (x : Nat → Port) (n ticks : Nat) : Prop where
  queue : (x 0).data=(seed n).2
  front : (x 0).front=0
  pc : (x 0).pc=0
  delay : (x 0).delayed=List.replicate 10 false
  room : 2≤(x 0).ray
  start : ∃p,Meter.State (x 0).cells (x 0).ray 0 p
  links : ∀j,j<ticks → Link (x j) (x (j+1))
  final : Meter.Open (x ticks).cells (x ticks).ray

variable {x : Nat → Port} {n ticks : Nat}

theorem Supply.window (h : Supply x n ticks) (j : Nat) (l : j≤ticks) :
    Meter.Open (x j).cells (x j).ray := by
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · exact h.final
  obtain ⟨_,_,_,a,b,_,_,_,_,_,z,_⟩ := h.links j g
  exact (key a b).open z

theorem Supply.prefix (h : Supply x n ticks) (j : Nat) (l : j≤ticks) :
    Healthy (x j) ∧ observe (x j)=run (seed n) j ∧
    (x j).cells=steps (x 0).cells (1212*j) ∧ (x j).ray=(x 0).ray+1854*j := by
  induction j with
  | zero =>
    refine ⟨⟨h.room,by simp [h.delay],?_⟩,?_,rfl,rfl⟩
    · rw [h.delay,show (List.replicate 10 false).count true=0 by decide]
      exact h.start
    · rw [observe,h.front,h.pc,h.delay,h.queue];rfl
  | succ j ih =>
    obtain ⟨a,b,c,d⟩ := ih (by omega)
    have v := h.links j (by omega)
    obtain ⟨e,g⟩ := next a v (h.window _ l)
    refine ⟨e,?_,?_,?_⟩
    · rw [g,b,run.add];rfl
    · rw [v.1,c,Nat.mul_succ,steps_add]
    · rw [v.2.1,d,Nat.mul_succ,Nat.add_assoc]

theorem Supply.raw (h : Supply x n ticks) (j : Nat) (l : j≤ticks) :
    flag (x j)=steps (x 0).cells (1212*j+15) ((x 0).ray+1854*j+10) ∧
    reports (x j)=alarm (run (seed n) j) := by
  obtain ⟨a,b,c,d⟩ := h.prefix j l
  constructor
  · rw [flag,Meter.probe,c,d,steps_add]
  · rw [(localProbe a (h.window j l)).2,b]

theorem first {k m : Nat} (r : m%5≠0)
    (h : Supply x (5^k*m) (instant (seed (5^k*m)) k)) :
    let t := instant (seed (5^k*m)) k
    (∀j,j<t → reports (x j)=false) ∧ reports (x t)=true ∧ (x t).front=1+phase m := by
  have v := valuation k m r
  dsimp only at v ⊢
  refine ⟨fun j g => (h.raw j (by omega)).2.trans (v.1 j g),
    (h.raw _ (Nat.le_refl _)).2.trans v.2.1,?_⟩
  rw [←v.2.2,←(h.prefix _ (Nat.le_refl _)).2.1]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort
