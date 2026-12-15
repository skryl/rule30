import Rule30.DoubleTapeBranchOrbit

/-! A physical pulse on the fifth carry ray tests the independent B
register both before and after its decrement. No intermediate reset. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

variable {x : Row} {q r s u v : Bool}

theorem cycle.plus (x : Row) (i k : Nat) :
    cycle x (i+k)=cycle (cycle x i) k := by
  rw [cycle,cycle,cycle,Nat.mul_add,add]

theorem Pair.steady (h : Pair x q r s u v) (m : Nat) :
    Pair (cycle x (16*m)) q r s u v ∧ cycle x (16*m) 183=x 183 := by
  induction m with
  | zero => rw [Nat.mul_zero,cycle,Nat.mul_zero,Ruler.origin];exact ⟨h,rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ,cycle.plus]
    exact ⟨ih.1.sixteen.1,ih.1.sixteen.2.1.trans ih.2⟩

set_option maxHeartbeats 4000000 in
theorem Pair.pulses (h : Pair x true true true u v) (a : x 183=true) :
    let z := frame x 16160
    frame x 24 182=(x 182 ^^ decide (second x=0)) ∧
    z 182=x 182 ∧
    frame z 24 182=(x 182 ^^ decide (second z=0)) := by
  obtain ⟨b,c⟩ := h.write a rfl
  have same : frame x 16160 182=x 182 := by
    rw [c]
    cases u <;> cases v <;> cases x 182 <;> decide
  refine ⟨?_,same,?_⟩
  · have t := (h.wide a rfl).slice 24 0 (by decide) (by decide)
    exact t.trans (by
      rw [second,h.bits.1,h.bits.2]
      cases u <;> cases v <;> cases x 182 <;> decide +kernel)
  have t := (h.next.wide b same).slice 24 0 (by decide) (by decide)
  exact t.trans (by
    rw [second,h.next.bits.1,h.next.bits.2]
    cases u <;> cases v <;> cases x 182 <;> decide +kernel)

theorem Pair.counts (h : Pair x true true true u v) :
    let z := frame x 16160
    let next := frame z 16160
    let held := frame next 16160
    value x=3 ∧ value z=0 ∧ frame x 3 187=true ∧
    second z=(second x+3)%4 ∧ second next=(second z+1)%4 ∧ second held=second next := by
  have initial : value x=3 := by rw [value,h.high.bits.2.1,h.high.bits.2.2.1];rfl
  have zero : value (frame x 16160)=0 := by
    rw [value,h.next.high.bits.2.1,h.next.high.bits.2.2.1];rfl
  refine ⟨initial,zero,h.flags.1.trans (by rw [zero];rfl),?_,?_,?_⟩
  · rw [second,second,h.next.bits.1,h.next.bits.2,h.bits.1,h.bits.2]
    cases u <;> cases v <;> decide
  · rw [second,second,h.next.next.bits.1,h.next.next.bits.2,h.next.bits.1,h.next.bits.2]
    cases u <;> cases v <;> decide
  rw [second,second,h.next.next.next.bits.1,h.next.next.next.bits.2,
    h.next.next.bits.1,h.next.next.bits.2]
  cases u <;> cases v <;> decide

theorem cycle.successor (x : Row) (k : Nat) :
    cycle x (k+1)=frame (cycle x k) 16160 := by
  rw [cycle,cycle,Nat.mul_succ,add]

/-- Every block begins with a decrement at A's zero crossing, followed
by an increment, then a hold. The target of the pulse is also a raw
carry bit. Its initial value is arbitrary and alternates between blocks. -/
theorem Pair.sequence (h : Pair x true true true u v) (a : x 183=true) (m : Nat) :
    let y := cycle x (16*m)
    let z := cycle x (16*m+1)
    let next := cycle x (16*m+2)
    let held := cycle x (16*m+3)
    value y=3 ∧ value z=0 ∧ frame y 3 187=true ∧
    second y=second x ∧ second z=(second y+3)%4 ∧
    second next=(second z+1)%4 ∧ second held=second next ∧
    frame y 24 182=(y 182 ^^ decide (second y=0)) ∧
    z 182=y 182 ∧ frame z 24 182=(y 182 ^^ decide (second z=0)) ∧
    cycle x (16*(m+1)) 182=(!y 182) := by
  obtain ⟨t,b⟩ := h.steady m
  obtain ⟨p,q,r,d,e,f⟩ := t.counts
  obtain ⟨j,k,l⟩ := t.pulses (b.trans a)
  have eq : second (cycle x (16*m))=second x := by
    rw [second,second,t.bits.1,t.bits.2,h.bits.1,h.bits.2]
  have g : cycle x (16*(m+1)) 182=(!cycle x (16*m) 182) := by
    rw [Nat.mul_succ,cycle.plus]
    exact t.sixteen.2.2
  rw [show 16*m+3=16*m+2+1 by omega,cycle.successor x (16*m+2),
    show 16*m+2=16*m+1+1 by omega,cycle.successor x (16*m+1),cycle.successor x (16*m)]
  exact ⟨p,q,r,eq,d,e,f,j,k,l,g⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
