import Rule30.CompassGrowthCounterLineCycle
import Rule30.CompassGrowthCounterLineStream

/-!
An arbitrary finite loop of INC and DECJZ instructions. Either exit
of any test can independently halt. The compiler does not select
a terminal test. A low live bit is retained at all later gates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Latch

structure Cell where
  op : Op
  normal : Bool
  zero : Bool
  deriving DecidableEq, Repr

abbrev Program (k : Nat) := Phase k → Cell
abbrev PC (k : Nat) := Option (Phase k)
abbrev State (k : Nat) := Two.Config (PC k)

variable {k : Nat} (p : Program k) (m : Money)

def operations : Ops k := fun i => (p i).op

def destination (q : Phase k) (stop : Bool) : PC k :=
  if stop then none else some (next q)

def instruction (q : Phase k) : Two.Instr (PC k) :=
  let n := destination q (p q).normal
  let z := destination q (p q).zero
  match (p q).op with
  | .incX => .incX n
  | .incY => .incY n
  | .decX => .decX n z
  | .decY => .decY n z

def machine : PC k → Two.Instr (PC k)
  | none => .halt
  | some q => instruction p q

def candidate (t : Nat) : State k :=
  let u := memory (operations p) m t
  ⟨some (slot k t),u.x,u.y⟩

def start (k : Nat) (m : Money) : State k := ⟨some (slot k 0),m.x,m.y⟩

def state (t : Nat) := iterateSource (Two.step (machine p)) (start k m) t

def hit (t : Nat) : Bool :=
  let c := p (slot k t)
  if flags (operations p) m t then c.zero else c.normal

def stream : Stream := fun i => ⟨hit p m i,hit p m i⟩

theorem stopped (c : State k) : Two.stopped (machine p) c ↔ c.pc=none := by
  rw [Two.stopped]
  cases c.pc with
  | none => exact iff_of_true rfl rfl
  | some q =>
    rw [machine,instruction]
    cases (p q).op <;> simp

theorem progress (t : Nat) :
    Two.step (machine p) (candidate p m t)=
      if hit p m t then {candidate p m (t+1) with pc := none} else candidate p m (t+1) := by
  have a : flags (operations p) m t=(p (slot k t)).op.flag (memory (operations p) m t) :=
    Pairing.test _ _ _
  rw [Two.step,candidate,candidate,update,hit,a]
  simp only [machine,instruction,operations,destination,advance]
  cases (p (slot k t)).op <;> simp only [Op.flag,Op.act,decide_eq_true_eq] <;>
    split <;> try simp_all
  all_goals split <;> rfl

theorem successor (t : Nat) :
    state p m (t+1)=Two.step (machine p) (state p m t) := Stop.successor _ _ _

theorem frozen {t : Nat} (h : (state p m t).pc=none) :
    state p m (t+1)=state p m t := by
  rw [successor,Two.step,h,machine]

theorem survives (t : Nat) :
    (state p m t).pc≠none → state p m t=candidate p m t := by
  induction t with
  | zero => intro _;rfl
  | succ t ih =>
    intro a
    by_cases b : (state p m t).pc=none
    · rw [frozen p m b] at a
      contradiction
    rw [successor,ih b,progress] at a ⊢
    split
    · rename_i e;rw [if_pos e] at a;exact False.elim (a rfl)
    rfl

theorem failure (t : Nat) :
    (state p m (t+1)).pc=none ↔ (state p m t).pc=none ∨ hit p m t=true := by
  by_cases h : (state p m t).pc=none
  · rw [frozen p m h]
    exact iff_of_true h (.inl h)
  have a := survives p m t h
  rw [successor,a,progress]
  cases hit p m t <;> simp [candidate]

theorem exactly (t : Nat) :
    (state p m t).pc=none ↔ ∃ i<t,hit p m i=true := by
  induction t with
  | zero =>
    change (some (slot k 0):PC k)=none ↔ _
    simp
  | succ t ih =>
    rw [failure,ih]
    constructor
    · rintro (⟨i,l,e⟩|e)
      · exact ⟨i,by omega,e⟩
      exact ⟨t,by omega,e⟩
    rintro ⟨i,l,e⟩
    by_cases a : i=t
    · exact .inr (by rw [←a];exact e)
    exact .inl ⟨i,by omega,e⟩

theorem within (t : Nat) (h : hit p m t=true) : ∃ i<limit k m,hit p m i=true := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : t<limit k m
    · exact ⟨_,a,h⟩
    obtain ⟨d,r⟩ := repeats (operations p) m _ (Nat.le_of_not_gt a)
    have e : k+1≤limit k m := by unfold limit;rw [Nat.succ_mul];omega
    rw [hit,d,r] at h
    exact ih (t-(k+1)) (by omega) h

theorem complete :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (start k m) ↔
      (state p m (limit k m)).pc=none := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,e⟩ := (exactly p m t).mp ((stopped p _).mp h)
    exact (exactly p m _).mpr (within p m i e)
  intro h
  exact ⟨limit k m,(stopped p _).mpr h⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Latch
