import Rule30.DoubleTapeBranchTable
import Rule30.DoubleTapeStrip

/-! An autonomous conditional update on a second physical counter.
The same data cells receive an increment, a hold, and a decrement
at selected phases of the first counter. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

private def Band (x : Row) (v : Nat) := Strip x 17 v

def Pair (x : Row) (q r s u v : Bool) := Band x (branchWord q r s u v)

def second (x : Row) := (x 185).toNat+2*(x 184).toNat

def action (a b : Nat) (s : Bool) :=
  if a=0 then (if s then (b+1)%4 else (4-b)%4)
  else if a=1 then b
  else if a=2 then (if s then (b+2)%4 else b)
  else (if s then (b+3)%4 else (6-b)%4)

variable {x : Row} {v : Nat}

private theorem runChunks (h : Band x v) (k : Nat) :
    Band (frame x (101*k)) (branchTrace v k) := by
  induction k generalizing v x with
  | zero => rw [Nat.mul_zero,Ruler.origin,branchTrace];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,branchTrace]
    exact ih (Strip.chunk (width:=17) h)


variable {q r s u z : Bool}

theorem Pair.next (h : Pair x q r s u z) :
    Pair (frame x 16160) (!q) (r ^^ q) (s ^^ (q && !r))
      (u ^^ (s && (q == r))) (z ^^ lowerStep q r s u) := by
  have e := runChunks h 160
  rw [branchTable] at e
  exact e

theorem Pair.high (h : Pair x q r s u z) : Device x true q r (!q) s := by
  refine ⟨(install _ _ _ _ _).1,?_,h.2.2⟩
  intro i hi
  have test (a b c d e : Bool) (k : Fin 15) :
      (branchWord a b c d e).testBit (k.val+2)=(word true a b (!a) c).testBit k.val := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +revert +kernel
  rw [show (186:Int)+i=201-↑(17:Nat)+↑(i+2:Nat) by omega,h.2.1 _ (by omega)]
  exact test _ _ _ _ _ ⟨i,hi⟩

theorem Pair.bits (h : Pair x q r s u z) : x 185=u ∧ x 184=z := by
  have test (a b c d e : Bool) :
      (branchWord a b c d e).testBit 1=d ∧ (branchWord a b c d e).testBit 0=e := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  exact ⟨(h.2.1 1 (by decide)).trans (test _ _ _ _ _).1,
    (h.2.1 0 (by decide)).trans (test _ _ _ _ _).2⟩

def paired (q r s u z : Bool) : Row := fun j =>
  if 184≤j ∧ j<201 then (branchWord q r s u z).testBit (j-184).toNat else stock 0 j

theorem paired.install (q r s u z : Bool) : Pair (paired q r s u z) q r s u z := by
  refine ⟨?_,?_,?_⟩
  · cases q <;> cases r <;> cases s <;> cases u <;> cases z <;> decide
  · intro i hi
    rw [paired,if_pos (by omega),show (201-↑(17:Nat)+(i:Int)-184).toNat=i by omega]
  intro j hj
  exact if_neg (by omega)

theorem second.test (x : Row) : frame x 1 183=x 183 ↔ second x=0 := by
  rw [tick,show (183:Int)+1=184 by decide,show (183:Int)+2=185 by decide,second]
  cases x 183 <;> cases x 184 <;> cases x 185 <;> decide

theorem Pair.step (h : Pair x q r s u z) :
    second (frame x 16160)=action (value x) (second x) (x 186) := by
  obtain ⟨_,a,b,_,c⟩ := h.high.bits
  obtain ⟨d,e⟩ := h.bits
  obtain ⟨f,g⟩ := h.next.bits
  rw [second,second,value,a,b,c,d,e,f,g]
  cases q <;> cases r <;> cases s <;> cases u <;> cases z <;> decide

set_option maxHeartbeats 10000000 in
theorem Pair.flags (h : Pair x q r s u z) :
    frame x 3 187=decide (value (frame x 16160)=0) ∧
    frame x 5 187=decide (value x≠0) ∧
    frame x 7 187=decide (value x=1) ∧
    frame x 16160 186=(x 186 ^^ frame x 7 187) := by
  obtain ⟨_,a,b,_,c⟩ := h.high.bits
  obtain ⟨_,d,e,_,f⟩ := h.next.high.bits
  rw [show (187:Int)=201-↑(17:Nat)+↑(3:Nat) by decide,
    Strip.slice (width:=17) h 3 3 (by decide) (by decide),Strip.slice (width:=17) h 5 3 (by decide) (by decide),
    Strip.slice (width:=17) h 7 3 (by decide) (by decide),value,value,a,b,c,d,e,f]
  cases q <;> cases r <;> cases s <;> cases u <;> cases z <;> decide +kernel

/-- The operations arise on one autonomous trajectory. A and B
remain literal two-bit values throughout. Both have fixed probes. -/
theorem branch (h : Pair x q r s u z) (i : Nat) :
    let y := cycle x i
    let next := cycle x (i+1)
    value next=(value y+1)%4 ∧
    frame y 3 187=decide (value next=0) ∧
    frame y 5 187=decide (value y≠0) ∧
    frame y 7 187=decide (value y=1) ∧
    next 186=(y 186 ^^ frame y 7 187) ∧
    (frame y 1 183=y 183 ↔ second y=0) ∧
    second next=action (value y) (second y) (y 186) := by
  have active (m : Nat) : ∃ a b c d e, Pair (cycle x m) a b c d e := by
    induction m with
    | zero =>
      rw [cycle,Nat.mul_zero,Ruler.origin]
      exact ⟨_,_,_,_,_,h⟩
    | succ m ih =>
      obtain ⟨_,_,_,_,_,v⟩ := ih
      rw [show cycle x (m+1)=frame (cycle x m) 16160 by
        rw [cycle,cycle,Nat.mul_succ,add]]
      exact ⟨_,_,_,_,_,v.next⟩
  obtain ⟨_,_,_,_,_,e⟩ := active i
  rw [show cycle x (i+1)=frame (cycle x i) 16160 by
    rw [cycle,cycle,Nat.mul_succ,add]]
  obtain ⟨a,b,c,d⟩ := e.flags
  exact ⟨e.high.ready.next.2,a,b,c,d,second.test _,e.step⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
