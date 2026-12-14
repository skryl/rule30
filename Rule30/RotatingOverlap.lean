import Rule30.RotatingLoop

/-!
Two banks overlap in two raw cells. The upper bank writes an accumulator
at tick 80. The lower bank uses that very value as its address at tick
4,485. The banks then repeat in step every 3,705 ticks. In the active
mode, the next two visits change opposite destinations.
-/
namespace Rule30.Rotor
open Ruler Plan.Packed

def Header (x : Row) (j : Int) := x (j+3)=true ∧ x (j+2)=true ∧ x (j+1)=true

structure Linked (x : Row) (j : Int) (n : Nat) : Prop where
  header : Header x j
  power : Powered x (j+3) (4485+3705*n)

/-- Tick 80 on the upper bank. Its target at j−1 is the address ray of
the lower bank. -/
def sent (x : Row) (j : Int) (k : Nat) := frame x (3705*k+80) (j-1)

/-- Start of the corresponding lower-bank instruction. -/
def receiver (x : Row) (k : Nat) := frame x (3705*k+4485)

variable {x : Row} {j : Int} {k n : Nat}

private theorem header_eq (h : Header x j) :
    observe x (j+3)=⟨true,true,true,x j,x (j-1)⟩ := by
  rw [observe,h.1,show j+3-1=j+2 by omega,h.2.1,show j+3-2=j+1 by omega,h.2.2,
    show j+3-3=j by omega,show j+3-4=j-1 by omega]

private theorem unpack {a b : Bool} (h : observe x (j+3)=⟨true,true,true,a,b⟩) :
    Header x j ∧ x j=a ∧ x (j-1)=b := by
  rw [observe,show j+3-1=j+2 by omega,show j+3-2=j+1 by omega,
    show j+3-3=j by omega,show j+3-4=j-1 by omega] at h
  exact ⟨⟨congrArg Bank.mode h,congrArg Bank.address h,congrArg Bank.low h⟩,
    congrArg Bank.high h,congrArg Bank.target h⟩

theorem Linked.transmit (h : Linked x j n) :
    frame x 80 j=(!x j) ∧ frame x 80 (j-1)=(x (j-1) ^^ x j) := by
  have e := (h.power.shrink (show 80≤4485+3705*n by omega)).instruction
  rw [header_eq h.header] at e
  have a := congrArg Bank.high e
  have b := congrArg Bank.target e
  simp only [observe,Bank.instruction,Bank.selected,if_true,show j+3-3=j by omega,
    show j+3-4=j-1 by omega] at a b
  exact ⟨by simpa using a,b⟩

theorem Linked.cycle (h : Linked x j n) :
    Header (frame x 3705) j ∧ frame x 3705 j=x j ∧
    frame x 3705 (j-1)=(x (j-1) ^^ (!x j)) := by
  have e := (h.power.shrink (show 3705≤4485+3705*n by omega)).cycle
  rw [header_eq h.header] at e
  have z : ∀ a b, (Bank.mk true true true a b).cycle =
      ⟨true,true,true,a,b ^^ (!a)⟩ := by decide
  rw [z] at e
  exact unpack e

theorem Linked.step (h : Linked x j (n+1)) : Linked (frame x 3705) j n := by
  refine ⟨h.cycle.1,Powered.again ?_⟩
  rw [show 3705+(4485+3705*n)=4485+3705*(n+1) by omega]
  exact h.power

theorem Linked.shrink (h : Linked x j n) (lt : k≤n) : Linked x j k :=
  ⟨h.header,h.power.shrink (by omega)⟩

theorem Linked.later (h : Linked x j (k+n)) : Linked (frame x (3705*k)) j n := by
  induction k generalizing x with
  | zero => rw [Nat.zero_add] at h;simpa only [Nat.mul_zero,origin]
  | succ k ih =>
    rw [show k+1+n=k+n+1 by omega] at h
    rw [show 3705*(k+1)=3705+3705*k by omega,add]
    exact ih h.step

private theorem drift (i : Int) : frame ground 780 i = ground (i+3) := by
  rw [show 780=195*4 by rfl,shifts,ground,pattern,pattern]
  congr 1;omega

private theorem pass (h : Powered x (j+3) (780+n)) (head : Header x j) :
    Powered (frame x 780) j n ∧ frame x 780 j=x j ∧ frame x 780 (j-1)=(!x (j-1)) := by
  have e := (h.shrink (show 780≤780+n by omega)).partial (header_eq head)
  obtain ⟨z,a,b⟩ := unpack e
  refine ⟨?_,a,b⟩
  intro i lo hi
  by_cases far : j+3<i
  · have v : frame x 780 i=frame (fun k => ground (k+(-(j+3+1)))) 780 i := by
      apply light_cone
      intro k l r
      rw [h _ (by omega) (by omega)];rfl
    rw [v,shift_frame,drift,show i+-(j+3+1)+3=i-(j+1) by omega]
  rcases (show i=j+1 ∨ i=j+2 ∨ i=j+3 by omega) with h|h|h
  · rw [h,z.2.2,show j+1-(j+1)=0 by omega];rfl
  · rw [h,z.2.1,show j+2-(j+1)=1 by omega];rfl
  rw [h,z.1,show j+3-(j+1)=2 by omega];rfl

/-- The first receipt. Every one of the lower bank's instruction
periods remains available after the transfer. -/
theorem Linked.lower (h : Linked x j n) :
    Window (frame x 4485) j n ∧ frame x 4485 j=x j ∧
    frame x 4485 (j-1)=frame x 80 (j-1) := by
  obtain ⟨s,a,b⟩ := h.cycle
  have q : Powered (frame x 3705) (j+3) (780+3705*n) :=
    Powered.again (by rw [show 3705+(780+3705*n)=4485+3705*n by omega];exact h.power)
  obtain ⟨r,c,d⟩ := pass q s
  rw [show 4485=3705+780 by rfl,add,c,d,a,b,h.transmit.2]
  exact ⟨r,rfl,by simp⟩

theorem Linked.mode (h : Linked x j n) (lt : k≤n) :
    frame x (3705*k) j=x j ∧
    frame x (3705*k) (j-1)=(x (j-1) ^^ (!x j && decide (k%2=1))) := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have z : Linked (frame x (3705*k)) j 0 :=
      Linked.later (k:=k) (h.shrink (by omega))
    rw [Nat.mul_succ,add,z.cycle.2.1,z.cycle.2.2,a,b,
      show decide ((k+1)%2=1)= !decide (k%2=1) by exact Bool.eq_iff_iff.mpr (by simp;omega)]
    cases x j <;> cases x (j-1) <;> cases decide (k%2=1) <;> decide

theorem Linked.sent (h : Linked x j n) (lt : k≤n) :
    Rotor.sent x j k=((x (j-1) ^^ (!x j && decide (k%2=1))) ^^ x j) := by
  have z : Linked (frame x (3705*k)) j 0 :=
    Linked.later (k:=k) (h.shrink (by omega))
  rw [Rotor.sent,add,z.transmit.2,(h.mode lt).1,(h.mode lt).2]

/-- All transmissions are actual writes to the address cell. The
receiver reads the selected data into its target and flips only that
data cell. No value of the other three lower cells is required. -/
theorem Linked.handoff (h : Linked x j n) (lt : k<n) :
    let b := Rotor.sent x j k
    let y := receiver x k
    let u := frame y 80
    y (j-1)=b ∧ u (j-4)=(y (j-4) ^^ (if b then y (j-3) else y (j-2))) ∧
      u (j-2)=(y (j-2) ^^ (!b)) ∧ u (j-3)=(y (j-3) ^^ b) := by
  have z : Linked (frame x (3705*k)) j 1 :=
    Linked.later (k:=k) (h.shrink (by omega))
  obtain ⟨a,_,c⟩ := z.lower
  have b := (show Powered (frame (frame x (3705*k)) 4485) j 3705 from a).shrink
    (show 80≤3705 by decide)
  have e := b.instruction
  dsimp only [receiver,Rotor.sent]
  rw [add x (3705*k) 4485,add x (3705*k) 80,← c]
  generalize frame (frame x (3705*k)) 4485 = p at e ⊢
  have tgt := congrArg Bank.target e
  have lo := congrArg Bank.low e
  have hi := congrArg Bank.high e
  simp only [observe,Bank.instruction,Bank.selected] at tgt lo hi
  exact ⟨rfl,tgt,lo,hi⟩

/-- A diagnostic change at tick 80 changes the address at 4485 and
hence interchanges which cell the receiver writes at tick 4565. -/
theorem Linked.diagnostic (h : Linked x j 1) :
    let v := frame x 80
    let y : Row := fun i => if i=j-1 then !(v i) else v i
    let a := frame x 4485
    let b := frame y 4405
    a (j-1)≠b (j-1) ∧
    (frame a 80 (j-2) ≠ a (j-2) ↔ frame b 80 (j-3) ≠ b (j-3)) ∧
    (frame a 80 (j-3) ≠ a (j-3) ↔ frame b 80 (j-2) ≠ b (j-2)) := by
  let v := frame x 80
  let y : Row := fun i => if i=j-1 then !(v i) else v i
  let a := frame x 4485
  let b := frame y 4405
  have e : Rightmost y v (j-1) := by
    constructor
    · simp [y]
    intro i hi
    exact if_neg (by omega)
  have z : Rightmost b a (j-1) := by
    have t := front e 4405
    unfold v at t
    rw [← add,show 80+4405=4485 by rfl] at t
    exact t
  have u : Powered a j 3705 := h.lower.1
  have w : Powered b j 3705 :=
    (show Window a j 1 from u).copy (fun i hi => z.2 i (by omega))
  have ea := (u.shrink (show 80≤3705 by decide)).instruction
  have eb := (w.shrink (show 80≤3705 by decide)).instruction
  have low (p : Row) (ep : observe (frame p 80) j=(observe p j).instruction) :
      frame p 80 (j-2)≠p (j-2) ↔ p (j-1)=false := by
    have g := congrArg Bank.low ep
    simp only [observe,Bank.instruction] at g
    rw [g];cases p (j-1) <;> cases p (j-2) <;> decide
  have high (p : Row) (ep : observe (frame p 80) j=(observe p j).instruction) :
      frame p 80 (j-3)≠p (j-3) ↔ p (j-1)=true := by
    have g := congrArg Bank.high ep
    simp only [observe,Bank.instruction] at g
    rw [g];cases p (j-1) <;> cases p (j-3) <;> decide
  refine ⟨Ne.symm z.1,?_,?_⟩
  · exact (low a ea).trans (((show ∀ x y : Bool, y≠x → (x=false ↔ y=true) by decide)
      _ _ z.1).trans (high b eb).symm)
  exact (high a ea).trans (((show ∀ x y : Bool, y≠x → (x=true ↔ y=false) by decide)
      _ _ z.1).trans (low b eb).symm)

private theorem drift2 (i : Int) : frame ground 1755 i = ground (i+2) := by
  rw [show 1755=195*9 by rfl,shifts,ground,pattern,pattern]
  congr 1;omega

theorem Linked.middle (h : Linked x j n) :
    Powered (frame x 1755) (j+1) (80+3705*n) ∧ frame x 1755 j=x j ∧
    frame x 1755 (j-1) = frame x 80 (j-1) := by
  have e := (h.power.shrink (show 1755≤4485+3705*n by omega)).middle (header_eq h.header)
  obtain ⟨z,a,b⟩ := unpack e
  refine ⟨?_,a,b.trans h.transmit.2.symm⟩
  intro i lo hi
  by_cases far : j+3<i
  · have v : frame x 1755 i=frame (fun k => ground (k+(-(j+3+1)))) 1755 i := by
      apply light_cone
      intro k l r
      rw [h.power _ (by omega) (by omega)];rfl
    rw [v,shift_frame,drift2,show i+-(j+3+1)+2=i-(j+1+1) by omega]
  rcases (show i=j+2 ∨ i=j+3 by omega) with rfl|rfl
  · rw [z.2.1,show j+2-(j+1+1)=0 by omega];rfl
  rw [z.1,show j+3-(j+1+1)=1 by omega];rfl

end Rule30.Rotor
