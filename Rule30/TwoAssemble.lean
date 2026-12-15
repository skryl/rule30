import Rule30.TwoRayCode

/-!
Turn a finite closed list of symbolic two-counter labels into a numeric
table. The spare final label is a halt. Even if a label appears twice,
every reachable jump goes to its first entry.
-/
namespace Rule30.Two.Assemble
variable {Q : Type} [DecidableEq Q]

def address (q : Q) : (xs : List Q) → Ray.Label xs.length
  | [] => 0
  | x::xs => if q=x then 0 else (address q xs).succ

theorem recover {q : Q} {xs : List Q} (h : q∈xs) :
    xs[(address q xs).val]?=some q := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : q=x
    · simp [address,e]
    simp only [address,if_neg e,Fin.val_succ,List.getElem?_cons_succ]
    exact ih (List.mem_cons.mp h |>.resolve_left e)

def wire (xs : List Q) (q : Q) := address q xs

def label (xs : List Q) : Instr Q → Instr (Ray.Label xs.length)
  | .halt => .halt
  | .incX q => .incX (wire xs q)
  | .incY q => .incY (wire xs q)
  | .decX a b => .decX (wire xs a) (wire xs b)
  | .decY a b => .decY (wire xs a) (wire xs b)

def table (p : Q → Instr Q) (xs : List Q) : Ray.Table xs.length := fun i =>
  match xs[i.val]? with
  | none => .halt
  | some q => label xs (p q)

def state (xs : List Q) (c : Config Q) : Ray.State xs.length := ⟨wire xs c.pc,c.x,c.y⟩

def Closed (p : Q → Instr Q) (xs : List Q) :=
  ∀ c : Config Q, c.pc∈xs → (step p c).pc∈xs

variable {xs : List Q} {p : Q → Instr Q} {c : Config Q}

theorem read (h : c.pc∈xs) (p : Q → Instr Q) :
    table p xs (state xs c).pc=label xs (p c.pc) := by
  simp [table,state,wire,recover h]

theorem advance (h : c.pc∈xs) (p : Q → Instr Q) :
    step (table p xs) (state xs c)=state xs (step p c) := by
  rw [step,read h,step]
  cases a : p c.pc <;> simp only [label,state]
  all_goals split <;> rfl

theorem stop (h : c.pc∈xs) (p : Q → Instr Q) :
    stopped (table p xs) (state xs c) ↔ stopped p c := by
  rw [stopped,read h,stopped]
  cases p c.pc <;> simp [label]

theorem Closed.run (g : Closed p xs) (h : c.pc∈xs) (n : Nat) :
    (iterateSource (step p) c n).pc∈xs ∧
    iterateSource (step (table p xs)) (state xs c) n=state xs (iterateSource (step p) c n) := by
  induction n generalizing c with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    rw [iterateSource,iterateSource,advance h]
    exact ih (g c h)

theorem Closed.equivalent (g : Closed p xs) (h : c.pc∈xs) :
    Halts (step p) (stopped p) c ↔
      Halts (step (table p xs)) (stopped (table p xs)) (state xs c) := by
  apply exists_congr
  intro n
  obtain ⟨a,b⟩ := g.run h n
  rw [b,stop a]

end Rule30.Two.Assemble
