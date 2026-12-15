import Rule30.QuickIslandsSignal

/-! Site 1 sends a prefix and a single data bit. Site 2 completes
a five-tick hit at the original spatial report time. The tests
here include all possible windows crossing slot boundaries. -/
namespace Rule30.Quick.Islands.Signal

def header (f : Nat → Bool) (t : Nat) :=
  f t && f (t+1) && f (t+2) && !f (t+3) && !f (t+4)

def code (f : Nat → Bool) (t : Nat) :=
  f t && !f (t+1) && f (t+2) && !f (t+3) && !f (t+4)

def block (o : Op) (v : Bool) := slot o.first o.second v

/-- The first five bits of every next slot are 01100 and 00001. -/
def pad (p : TapePair) := stack 240 p (6,16)

set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

private theorem first5 : ∀ a b v : Bool, ∀ i : Fin 5,
    (slot a b v).1.testBit i.val=(6:Nat).testBit i.val ∧
    (slot a b v).2.testBit i.val=(16:Nat).testBit i.val := by
  decide +kernel

private theorem openings : ∀ a b v : Bool, ∀ i : Fin 240,
    header (pad (slot a b v)).1.testBit i.val=(b && decide (i.val=73)) ∧
    code (pad (slot a b v)).2.testBit i.val=(Op.report ⟨a,b⟩ v && decide (i.val=73)) := by
  decide +kernel

private theorem replies : ∀ a b v : Bool,
    (slot a b v).1.testBit 78=Op.report ⟨a,b⟩ v := by
  decide +kernel

private theorem changes : ∀ a b v : Bool,
    (slot a b (!v)).1=(slot a b v).1 ^^^ (if b then 2^78 else 0) := by
  decide +kernel

theorem exclusive (o : Op) (v : Bool) (t : Nat) :
    (block o (!v)).1.testBit t ≠ (block o v).1.testBit t ↔
      o.second=true ∧ t=78 := by
  rw [block,block,changes,Nat.testBit_xor]
  cases b : o.second
  · simp
  rw [if_pos rfl,Nat.testBit_two_pow]
  by_cases l : t=78
  · subst t
    cases (slot o.first true v).1.testBit 78 <;> decide
  rw [decide_eq_false (by omega)]
  simp [l]

variable {P : Plan} {V : Nat → Bool} {X : Nat → Row}

def series (P : Plan) (V : Nat → Bool) (X : Nat → Row) :=
  ∀ k t, t<240 →
    X (240*k+t) 1=(block (P k) (V k)).1.testBit t ∧
    X (240*k+t) 2=(block (P k) (V k)).2.testBit t

theorem normal {u : Row} {v : Bool} (h : State (rail P 0) v u) :
    series P (reg P v) (run u) := by
  intro k t l
  rw [run_add]
  exact full (at_slot h k) t l

theorem horizon (h : series P V X) (k t : Nat) (l : t<245) :
    X (240*k+t) 1=(pad (block (P k) (V k))).1.testBit t ∧
    X (240*k+t) 2=(pad (block (P k) (V k))).2.testBit t := by
  simp only [pad,stack]
  by_cases a : t<240
  · rw [earlier a,earlier a]
    exact h k t a
  have b : 240≤t := by omega
  rw [later b,later b]
  have c := h (k+1) (t-240) (by omega)
  rw [show 240*(k+1)+(t-240)=240*k+t by omega] at c
  have d := first5 (P (k+1)).first (P (k+1)).second (V (k+1)) ⟨t-240,by omega⟩
  exact ⟨c.1.trans d.1,c.2.trans d.2⟩

def announced (X : Nat → Row) := header fun t => X t 1
def hit (X : Nat → Row) := code fun t => X t 2

theorem within (h : series P V X) (k t : Nat) (l : t<240) :
    announced X (240*k+t)=((P k).second && decide (t=73)) ∧
    hit X (240*k+t)=((P k).report (V k) && decide (t=73)) := by
  simp only [announced,header,hit,code,Nat.add_assoc]

  rw [(horizon h k t (by omega)).1,
      (horizon h k t (by omega)).2,
      (horizon h k (t+1) (by omega)).1,
      (horizon h k (t+1) (by omega)).2,
      (horizon h k (t+2) (by omega)).1,
      (horizon h k (t+2) (by omega)).2,
      (horizon h k (t+3) (by omega)).1,
      (horizon h k (t+3) (by omega)).2,
      (horizon h k (t+4) (by omega)).1,
      (horizon h k (t+4) (by omega)).2]
  exact openings (P k).first (P k).second (V k) ⟨t,l⟩

theorem data (h : series P V X) (k : Nat) :
    X (240*k+78) 1=(P k).report (V k) :=
  (h k 78 (by decide)).1.trans (replies (P k).first (P k).second (V k))

theorem parse (h : series P V X) (t : Nat) :
    announced X t=true ↔ ∃ k,(P k).second=true ∧ t=240*k+73 := by
  constructor
  · intro y
    have a := (within h (t/240) (t%240) (by omega)).1
    rw [Nat.div_add_mod,y,eq_comm,Bool.and_eq_true,decide_eq_true_eq] at a
    exact ⟨_,a.1,by omega⟩
  rintro ⟨k,b,rfl⟩
  rw [(within h k 73 (by decide)).1,b];rfl

end Rule30.Quick.Islands.Signal
