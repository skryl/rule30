import Rule30.RetainFeedback

/-!
The stored low bit also drives a distinct selective write. After
crossing the gap and supplying the low read, its complement is used
as an address on the two wires immediately below it. The choice is
made before the next late write. The high data cell participates in
both banks.
-/
namespace Rule30.Rotor.Retain
open Ruler

def Port (x : Row) (j : Int) (s : Slot) : Prop :=
  ∃ z, Linked z j 2 ∧ frame z 1755=frame x s.get

variable {x y : Row} {i : Nat} {j : Int} {p : Nat} {s : Slot}

theorem port (far : threshold 5≤i) (s : Slot) : Port (sample i) (atSite i) s := by
  let x := burst i 0
  have h : Linked x (atSite i) 5 := (repeated (enough far) 0).1
  have e : sample i=frame x 1755 := by
    simp only [sample,startTime,x,burst,visit,Nat.mul_zero,Nat.zero_add,add]
  cases b : s.begin with
  | false =>
    refine ⟨x,h.shrink (by decide),?_⟩
    rw [e,Slot.get,b,phaseTime,if_neg (by decide),origin]
  | true =>
    refine ⟨frame x 3705,h.step.shrink (by decide),?_⟩
    rw [e,Slot.get,b,phaseTime,if_pos rfl,← add,← add,Nat.add_comm]

/-- Timings relative to any stored output. The read uses both
preserved bits. Its low output directly chooses the next destination.
The target of that second operation sees exactly the selected datum. -/
theorem Station.branch (h : Station x j p s) (link : Port x j s)
    (e : Above y (frame x s.endTime) j) :
    let q := frame y (s.gap p)
    let a := frame q 80
    let r := frame q 6435
    let u := frame q 6515
    reg q j=reg y j ∧
      a (j-1)=(y (j-1) ^^ !y j) ∧ r (j-1)=a (j-1) ∧
      u (j-2)=(r (j-2) ^^ !a (j-1)) ∧ u (j-3)=(r (j-3) ^^ a (j-1)) ∧
      u (j-4)=(r (j-4) ^^ (if a (j-1) then r (j-3) else r (j-2))) := by
  obtain ⟨z,b,c⟩ := link
  let q := frame y (s.gap p)
  obtain ⟨v,d⟩ := h.keep e
  rw [← c] at d
  obtain ⟨w,f,g⟩ := b.follow (by decide) d
  have lo : q (j-1)=y (j-1) := congrArg Triple.low v
  have mode : q j=y j := congrArg Triple.addr v
  change frame q 80 (j-1)=(q (j-1) ^^ !q j) at g
  rw [mode,lo] at g
  have simple (r : Row) (v : Bool) (b : Powered r j 80) (addr : r (j-1)=v) :
      frame r 80 (j-2)=(r (j-2) ^^ !v) ∧ frame r 80 (j-3)=(r (j-3) ^^ v) ∧
      frame r 80 (j-4)=(r (j-4) ^^ (if v then r (j-3) else r (j-2))) := by
    have a := b.instruction
    have l := congrArg Bank.low a
    have u := congrArg Bank.high a
    have t := congrArg Bank.target a
    simp only [observe,Bank.instruction,Bank.selected,addr] at l u t
    exact ⟨l,u,t⟩
  dsimp only
  rw [show 6515=6435+80 by rfl,add _ 6435 80]
  exact ⟨v,g,f,simple _ _ w f⟩

/-- The selected destination is reversed by one physical edit at an
earlier low write. Other receiver inputs may change during transit. -/
theorem Station.direction (h : Station x j p s) (link : Port x j s)
    (e : Above y (frame x s.endTime) j) :
    let z := invert y (j-1)
    let a := frame y (s.gap p)
    let b := frame z (s.gap p)
    let r := frame a 6435
    let t := frame b 6435
    let u := frame a 6515
    let v := frame b 6515
    r (j-1)≠t (j-1) ∧
      (u (j-2)≠r (j-2) ↔ v (j-3)≠t (j-3)) ∧
      (u (j-3)≠r (j-3) ↔ v (j-2)≠t (j-2)) := by
  let z := invert y (j-1)
  have right : Above z y j := fun k hk => if_neg (by omega)
  have m : z j=y j := if_neg (by omega)
  have l : z (j-1)=(!y (j-1)) := if_pos rfl
  obtain ⟨_,a,b,c,d,_⟩ := h.branch link e
  obtain ⟨_,v,w,u,t,_⟩ := h.branch link (right.thenEq e)
  dsimp only
  rw [b,w,c,d,u,t,a,v,m,l]
  have one (q x y : Bool) : (x ^^ !q)≠x ↔ (y ^^ !q)≠y := by
    decide +revert +kernel
  have two (q x y : Bool) : (x ^^ q)≠x ↔ (y ^^ q)≠y := by
    decide +revert +kernel
  rw [show (!y (j-1) ^^ !y j)= !(y (j-1) ^^ !y j) by
    cases y (j-1) <;> cases y j <;> decide,Bool.not_not]
  exact ⟨by simp,one _ _ _,two _ _ _⟩

/-- A single changed low cell produces two different later decisions.
First the second bank writes the opposite site. Then the high value
stored for the next gap is also different. -/
theorem Station.effects (h : Station x j p s) (link : Port x j s)
    (e : Above y (frame x s.endTime) j) (lo : y j=false) :
    let z := invert y (j-1)
    let r := frame (frame y (s.gap p)) 6435
    let t := frame (frame z (s.gap p)) 6435
    let a := frame (frame y p) (s.gap p)
    let b := frame (frame z p) (s.gap p)
    r (j-1)≠t (j-1) ∧
    frame y p (j-2)≠frame z p (j-2) ∧ a (j-2)≠b (j-2) ∧
    (a (j-3) ^^ frame a 80 (j-3)) ≠ (b (j-3) ^^ frame b 80 (j-3)) :=
  ⟨(h.direction link e).1,(h.low_test e lo).2.2⟩

/-- The same unmodified row, one fixed pair of phases, and
unboundedly many locations. -/
theorem network : ∃ t s, ∀ d : Nat, ∃ i,
    d≤i ∧ atSite i< -(d:Int) ∧ Station (frame start t) (atSite i) (2^i) s ∧
    Port (frame start t) (atSite i) s := by
  obtain ⟨t,s,h⟩ := shared
  refine ⟨t,s,?_⟩
  intro d
  obtain ⟨i,a,b,c,r,v⟩ := h d
  refine ⟨i,a,c,v,?_⟩
  rw [← r]
  exact port b _

end Rule30.Rotor.Retain
