import Rule30.PentaTollEastStrikeGridFifoSerial

/-! General FIFO sweeps can simulate a complete revolution of any
cyclic tag program. The tape is literal after a six-bit nonempty flag.
One finite transducer does all its work, with no persistent register
outside the tape. This is a source compiler, not a Rule 30 installer. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Tag
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 700

def pop (rule : Word) : Machine where
  Q := Option Bool
  memory := saved
  start := none
  pull q b := some (q.getD b)
  send q b := if q.isSome then [b] else []
  flush q := if q.getD false then rule else []

theorem tail (r : Word) (b : Bool) (w : Word) :
    (pop r).sweep (some b) w=w++if b then r else [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Machine.read]
    exact congrArg (List.cons a) ih

theorem first (r : Word) (b : Bool) (w : Word) :
    (pop r).step (b::w)=w++if b then r else [] := by
  rw [Machine.step,Machine.read]
  exact tail _ _ _

def table (p : CTS.Program) : Nat → Nat → Machine
  | _,0 => Machine.identity
  | i,n+1 =>
    (pop (p.rules ⟨i%p.size,Nat.mod_lt _ p.positive⟩)).thenDo (table p (i+1) n)

def wrap : Machine where
  Q := Bool
  memory := bit
  start := false
  pull _ _ := true
  send b a := if b then [a] else [true,true,true,true,true,true,a]
  flush _ := []

def mark : Word → Word
  | [] => []
  | b::w => true::true::true::true::true::true::b::w

theorem wrapper (w : Word) : wrap.step w=mark w := by
  have a (u : Word) : wrap.sweep true u=u := by
    induction u with
    | nil => rfl
    | cons b u ih => rw [Machine.read];exact congrArg (List.cons b) ih
  cases w with
  | nil => rfl
  | cons b w =>
    rw [Machine.step,Machine.read]
    exact congrArg (List.append [true,true,true,true,true,true,b]) (a w)

def strip : Machine := chain (List.replicate 6 (pop []))

theorem unmark (w : Word) : strip.step (mark w)=w := by
  have d (u : Word) : (pop []).step (true::u)=u := by rw [first,if_pos rfl,List.append_nil]
  cases w with
  | nil => rfl
  | cons b w =>
    rw [strip,mark]
    simp only [List.replicate_succ,List.replicate_zero,linked,idle,d]

theorem empty (w : Word) : halted (mark w) ↔ w=[] := by
  cases w <;> simp [halted,mark]

def compile (p : CTS.Program) := (strip.thenDo (table p 0 p.size)).thenDo wrap

def At (p : CTS.Program) (i : Nat) (c : CTS.Config p) (w : Word) :=
  c.tape=w ∧ (w≠[] → c.phase.val=i%p.size)

variable {p : CTS.Program} {c : CTS.Config p} {i : Nat} {w : Word}

theorem At.one (h : At p i c w) :
    At p (i+1) (CTS.next c) ((pop (p.rules ⟨i%p.size,Nat.mod_lt _ p.positive⟩)).step w) := by
  rcases c with ⟨q,u⟩
  rcases h with ⟨rfl,e⟩
  cases u with
  | nil => exact ⟨rfl,fun l => False.elim (l rfl)⟩
  | cons b u =>
    have d : q=⟨i%p.size,Nat.mod_lt _ p.positive⟩ := Fin.ext (e (by simp))
    rw [first,At,CTS.next,←d]
    simp only
    refine ⟨by cases b <;> simp,fun _ => ?_⟩
    rw [d]
    exact Nat.mod_add_mod _ _ _

theorem At.loop (h : At p i c w) (n : Nat) :
    At p (i+n) (iterateSource CTS.next c n) ((table p i n).step w) := by
  induction n generalizing i c w with
  | zero => rw [table,Machine.same,Nat.add_zero];exact h
  | succ n ih =>
    rw [table,Machine.composed,iterateSource,show i+(n+1)=i+1+n by omega]
    exact ih h.one

theorem At.turn (h : At p 0 c w) :
    At p 0 (iterateSource CTS.next c p.size) ((table p 0 p.size).step w) := by
  have a := h.loop p.size
  exact ⟨a.1,fun l => by rw [a.2 l,Nat.zero_add,Nat.mod_self,Nat.zero_mod]⟩

theorem add {Q : Type} (f : Q → Q) (x : Q) (j k : Nat) :
    iterateSource f x (j+k)=iterateSource f (iterateSource f x j) k := by
  induction j generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ j ih => rw [Nat.succ_add];exact ih _

theorem running (p : CTS.Program) (w : Word) (k : Nat) :
    ∃u,At p 0 (iterateSource CTS.next (CTS.initial p w) (p.size*k)) u ∧
      iterateSource (compile p).step (mark w) k=mark u := by
  induction k with
  | zero => exact ⟨w,⟨rfl,fun _ => (Nat.zero_mod _).symm⟩,rfl⟩
  | succ k ih =>
    obtain ⟨u,a,b⟩ := ih
    rw [Nat.mul_succ,add,add,iterateSource,iterateSource,
      b,compile,Machine.composed,Machine.composed,unmark,wrapper]
    exact ⟨_,a.turn,rfl⟩

theorem tape (p : CTS.Program) (w : Word) (k : Nat) :
    iterateSource (compile p).step (mark w) k=
      mark (iterateSource CTS.next (CTS.initial p w) (p.size*k)).tape := by
  obtain ⟨u,a,b⟩ := running p w k
  rw [b,a.1]

theorem enough (h : CTS.halted c) (n : Nat) :
    CTS.halted (iterateSource CTS.next c n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : CTS.next c=c := by rw [CTS.next,show c.tape=[] from h]
    rw [iterateSource,e]
    exact ih

theorem correct (p : CTS.Program) (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial p w) ↔ Halts (compile p).step halted (mark w) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [tape,empty]
    have u := Nat.le_mul_of_pos_left n p.positive
    have e := enough h (p.size*n-n)
    rw [←add,Nat.add_sub_of_le u] at e
    exact e
  rintro ⟨n,h⟩
  rw [tape,empty] at h
  exact ⟨p.size*n,h⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Tag
