import Rule30.LampLoopWire

/-!
The same transfer writes the new control and the new data bit.
The detector at sites zero through two sees the gate. The fixed
instruction detector at sites minus six through one sees the next
instruction exactly eight or sixteen ticks after the current one.
-/
namespace Rule30.Quick.LampLoop

open LampNand (transferOf)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- A transfer as it occurs on the orbit. Time zero is one tick before
the NAND instruction, and site four is both source and destination. -/
structure Branch (u : Row) (b : Bool) : Prop where
  source : u 4=b
  compute : Pace.Computes (run u 1)
  operands : run u 1 3=(!b) ∧ run u 1 4=true
  answer : Pace.answer (run u 1)=b
  capture : run u 4 2=b
  gateHit : (gate b).fires (run u 7)
  copies : run u 8 1=b ∧ run u 8 2=b
  data : run u 8 4=(b ^^ key (run u 4))
  timing : ∀ t, 0<t → t≤Pace.gap b →
    (Pace.clocked.fires (run u (1+t)) ↔ t=Pace.gap b)
  /-- Separate comparison trajectories. They start from the physical
  capture row and may replace just the cell holding the transfer. -/
  compare : ∀ a : Bool, let v := put (run u 4) a
    Pace.Starts v a ∧ run v 4 4=(a ^^ key (run u 4))

variable {x : Nat} {b : Bool} {u : Row}

theorem branch (h : Ready x) (d : transferOf b x=true) : Branch (row x) b := by
  obtain ⟨a,s,g⟩ := LampNand.relay h d
  rw [transferOf,Bool.and_eq_true,beq_iff_eq] at d
  obtain ⟨c,e,_,z⟩ := Pace.control h d.1
  have v := e.trans a
  refine ⟨a,c,?_,v,s.1.trans a,g,⟨s.2.2.1.trans a,s.2.2.2.1.trans a⟩,?_,?_,?_⟩
  · have l := h.1
    simp only [transfer,enable,augend,addend,Bool.and_eq_true,Bool.not_eq_true',
      Bool.or_eq_true] at d
    obtain ⟨⟨⟨q,p⟩,r⟩,f⟩ := d
    change localRule (x.testBit 1) (x.testBit 2) (x.testBit 3) = _ ∧
      localRule (x.testBit 2) (x.testBit 3) (x.testBit 4) = _
    rw [l,q,p]
    obtain r|r := r
    · simp [localRule,←f,r]
    simp [localRule,←f,r]
  · rw [writeBack h d.1,a]
  · intro t lo hi
    rw [run_add]
    rw [←v] at hi ⊢
    exact c.2.2.2.2.2 t lo hi
  intro k
  have f := z k
  rw [Pace.input,←run_add] at f
  exact ⟨f,write (shape h d.1) k⟩

theorem Branch.alarm (p : Branch u b) : Quick.alarm.fires (run u 7) ↔ b=false := by
  rw [Quick.alarm,gate_iff]
  obtain ⟨a,d,e⟩ := (gate_iff _ _).mp p.gateHit
  simp only [a,d,e,true_and]

/-- A low transfer is preceded by a register copy which controls
the pair of complementary sites four and five. Both copies agree on
the actual row. The comparison changes only the first copy. -/
structure Feedback (u : Row) : Prop where
  equal : u 1=u 2
  actual : Branch (run u 8) false
  actualTail : run u 8 5=true
  other : Branch (run (reverse u) 8) true
  otherTail : run (reverse u) 8 5=false

theorem feedback (h : Ready x) (d : transferOf false (Quick.next x)=true) :
    Feedback (row x) := by
  obtain ⟨e,p⟩ := rejoins h d
  refine ⟨h.1.symm,?_,?_,?_,?_⟩
  · rw [h.pass]
    exact branch h.next d
  · rw [h.pass]
    exact (pair h.next d).2.2.2.2
  · rw [e]
    exact branch p.ready p.transfers
  rw [e]
  exact p.2.2.2.2

/-- On an enabled round reversing the first copy changes only site
two one tick later. Both NAND operand cells are left alone. -/
theorem isolate (a : Pace.Active x) :
    run (reverse (row x)) 1=put (Pace.input x) true := by
  have q : row x 1=true := a.2
  have r : row x 2=true := a.1.1.trans a.2
  funext i
  change localRule (reverse (row x) (i-1)) (reverse (row x) i) (reverse (row x) (i+1)) =
    if i=2 then true else localRule (row x (i-1)) (row x i) (row x (i+1))
  by_cases j : i=2
  · subst i
    simp [reverse,localRule,q,r]
  by_cases k : i=1
  · subst i
    simp [reverse,localRule,q,r]
  by_cases l : i=0
  · subst i
    have z : row x 0=true := rfl
    simp [reverse,localRule,q,z]
  rw [if_neg j,reverse,if_neg (by omega),reverse,if_neg k,reverse,if_neg (by omega)]

/-- Two consecutive instructions. The first computes one. Its input
row carries the relevant copy to the blank next to the two operands.
The next instruction then computes zero. -/
structure Turn (u : Row) : Prop extends Feedback u where
  enabled : u 1=true
  first : Pace.Computes (run u 1)
  firstAnswer : Pace.answer (run u 1)=true
  isolated : run (reverse u) 1=put (run u 1) true

theorem turn (a : Pace.Active x) (d : transferOf false (Quick.next x)=true) :
    Turn (row x) := by
  have v : enable (Quick.next x)=true := (pair a.1.next d).1
  exact ⟨feedback a.1 d,a.2,Pace.computes a,
    (Pace.read a).2.2.trans ((Pace.update a).symm.trans v),isolate a⟩

/-- Both alarms are tested at the same ordinary tick, on the actual
trajectory and its one-site comparison. -/
theorem Feedback.decision (h : Feedback u) :
    alarm.fires (run u 15) ∧ ¬alarm.fires (run (reverse u) 15) ∧
    ¬Pace.clocked.fires (run u 17) ∧ Pace.clocked.fires (run (reverse u) 17) ∧
    Pace.clocked.fires (run u 25) := by
  rw [show 15=8+7 by decide,show 17=8+(1+8) by decide,show 25=8+(1+16) by decide,
    run_add u 8 7,run_add (reverse u) 8 7,run_add u 8 (1+8),
    run_add (reverse u) 8 (1+8),run_add u 8 (1+16)]
  rw [h.actual.alarm,h.other.alarm,h.actual.timing 8 (by decide) (by decide),
    h.other.timing 8 (by decide) (by decide),h.actual.timing 16 (by decide) (by decide)]
  decide

end Rule30.Quick.LampLoop
