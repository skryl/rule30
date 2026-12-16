import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryMachine

/-!
Four cells on the moving front. A control y and a target x
occupy distinct locations. After two updates the same four
positions relative to the front hold y and x exclusive-or y.
Two more updates restore the incoming packet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry

structure Edge (z : Row) (q : Int) (a b c : Bool) : Prop where
  empty : Payload.clear z q
  tip : z q=true
  one : z (q-1)=a
  two : z (q-2)=b
  three : z (q-3)=c

def packet (z : Row) (q : Int) (y x : Bool) := Edge z q (!y) false (!x)
def signal (z : Row) (q : Int) (t : Nat) := run z t q
def burst (f : Stream) (t : Nat) (y x : Bool) :=
  f t=true ∧ f (t+1)=y ∧ f (t+2)=false ∧ f (t+3)=x

variable {z : Row} {q : Int} {a b c y x : Bool}

theorem Edge.move (e : Edge z q a b c) :
    Edge (step z) (q+1) (!a) (!b) (c ^^ (a || b)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Payload.outside e.empty 1
  · rw [step,show q+1-1=q by omega,e.tip,e.empty _ (by omega),e.empty _ (by omega)]
    rfl
  · rw [show q+1-1=q by omega,step,e.one,e.tip,localRule]
    simp
  · rw [show q+1-2=q-1 by omega,step,show q-1-1=q-2 by omega,show q-1+1=q by omega,
      e.two,e.one,e.tip,localRule]
    simp
  rw [show q+1-3=q-2 by omega,step,show q-2-1=q-3 by omega,show q-2+1=q-1 by omega,
    e.three,e.two,e.one,localRule,Bool.or_comm]

theorem packet.half (e : packet z q y x) :
    Edge (run z 1) (q+1) y true (x ^^ y) := by
  have h := Edge.move e
  cases y <;> cases x <;> exact h

theorem packet.xor (e : packet z q y x) :
    packet (run z 2) (q+2) y (x ^^ y) := by
  have h := e.half.move
  rw [show q+1+1=q+2 by omega] at h
  cases y <;> cases x <;> exact h

theorem packet.trace (e : packet z q y x) : burst (signal z q) 0 y x := by
  refine ⟨e.tip,?_,?_,?_⟩
  · have h := e.half.one
    rw [show q+1-1=q by omega] at h
    exact h
  · have h := Edge.two e.xor
    rw [show q+2-2=q by omega] at h
    exact h
  have h := e.xor.half.three
  rw [show q+2+1-3=q by omega,←run_add] at h
  cases x <;> cases y <;> exact h

theorem packet.four (e : packet z q y x) :
    packet (run z 4) (q+4) y x := by
  have h := e.xor.xor
  rw [show q+2+2=q+4 by omega,←run_add] at h
  cases x <;> cases y <;> exact h

theorem packet.repeat (e : packet z q y x) (k : Nat) :
    packet (run z (4*k)) (q+↑(4*k:Nat)) y x := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,Int.natCast_add,←Int.add_assoc]
    exact ih.four

theorem packet.six (e : packet z q y x) :
    packet (run z 6) (q+6) y (x ^^ y) := by
  have h := e.four.xor
  rw [←run_add,show q+4+2=q+6 by omega] at h
  exact h

theorem packet.eighteen (e : packet z q y x) :
    packet (run z 18) (q+18) y (x ^^ y) := by
  have h := (e.repeat 4).xor
  rw [←run_add,show q+↑(4*4:Nat)+2=q+18 by omega] at h
  exact h

theorem packet.orbit (e : packet z q y x) (k : Nat) :
    packet (run z (18*k)) (q+↑(18*k:Nat)) y (value y x k) := by
  induction k with
  | zero => simpa [run,value]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,Int.natCast_add,←Int.add_assoc,value]
    exact ih.eighteen

theorem exposed {t : Nat} (e : packet (run z t) q y x) : burst (signal z q) t y x := by
  have a := e.trace
  simp only [burst,signal,Nat.zero_add,run,←run_add] at a ⊢
  exact a

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
