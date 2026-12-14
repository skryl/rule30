import Rule30.CompassProbeExample

/-!
A nonlinear write occurs at the located gate, regardless of depth.
The fourth raw cell D receives a signed AND. The new D and the next
cell E then control an XOR on F.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

variable {x : Row} {j : Int} {d : Nat}

theorem Gate.front (h : Gate x j) :
    frame x 5 j=x j ∧ frame x 5 (j-1)=x (j-1) ∧
    frame x 5 (j-2)=(x (j-2) ^^ (x j != x (j-1))) := by
  have a := offset.range x j
  have f := h.write 0 (by omega)
  have g := h.write 1 (by omega)
  have k := h.write 2 (by omega)
  rw [decide_eq_false (by omega),Bool.xor_false] at f g
  have v : decide (offset x j=2)=(x j != x (j-1)) := by
    rw [offset,route]
    split
    · simp_all
    split <;> simp_all
  rw [v] at k
  exact ⟨by simpa using f,g,k⟩

theorem Gate.pair (h : Gate x j) (g : Gate (frame x 5) j) :
    frame x 10 (j-3)=x (j-3) := by
  rw [show 10=5+5 by decide,add,g.logic,h.logic,h.front.1,h.front.2.1,h.front.2.2]
  exact (show ∀ m a b c d : Bool,
    compute m a b (c ^^ (a != b)) (compute m a b c d)=d by decide) _ _ _ _ _

theorem Lead.old (a : Lead x d) (k : Nat) (h : 20*k≤d) :
    frame x (10*k) (loc d-3)=x (loc d-3) := by
  induction k with
  | zero => rw [Nat.mul_zero,origin]
  | succ k ih =>
    have g := (a.local k (by omega)).1
    have f : Gate (frame (frame x (10*k)) 5) (loc d) := by
      rw [← add,show 10*k+5=5*(2*k+1) by omega]
      exact a.guard _ (by omega)
    rw [Nat.mul_succ,add,g.pair f,ih (by omega)]

def value (x : Row) (d : Nat) :=
  compute (mode (loc d)) (x (loc d)) (x (loc (d+1))) (x (loc (d+2))) (x (loc (d+3)))

def finish (d : Nat) := wait d+5

theorem Lead.logic (a : Lead x d) :
    frame x (finish d) (loc (d+3))=value x d := by
  let j := loc d
  have old : frame x (wait d) (j-3)=x (j-3) := a.old _ (by omega)
  have h : Gate (frame x (wait d)) j := (a.local _ (by omega)).1
  have same (i : Nat) (l : i≤2) : frame x (wait d) (j-i)=x (j-i) :=
    (a.local (d/20) (by omega)).2.2 i (by have := offset.range x (loc d);omega)
  rw [finish,add,loc.add,value,loc.add,loc.add,loc.add]
  change frame (frame x (wait d)) 5 (j-3)=
    compute (mode j) (x j) (x (j-1)) (x (j-2)) (x (j-3))
  rw [h.logic,old,show frame x (wait d) j=x j by simpa using same 0 (by decide),
    show frame x (wait d) (j-1)=x (j-1) from same 1 (by decide),
    show frame x (wait d) (j-2)=x (j-2) from same 2 (by decide)]

theorem consume (x : Row) (d : Nat) :
    frame x 1 (loc (d+5))=(x (loc (d+5)) ^^ (x (loc (d+3)) || x (loc (d+4)))) := by
  rw [Rotor.tick,show loc (d+5)+1=loc (d+4) by unfold loc;omega,
    show loc (d+5)+2=loc (d+3) by unfold loc;omega,Bool.or_comm]

theorem Lead.control (a : Lead x d) :
    let t := finish d
    let y := frame x t
    y (loc (d+3))=value x d ∧
    frame x (t+1) (loc (d+5))=
      (y (loc (d+5)) ^^ (value x d || y (loc (d+4)))) := by
  exact ⟨a.logic,by rw [add,consume,a.logic]⟩

end Rule30.Rotor.Front.Pair.Compass.Probe
