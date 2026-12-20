import Rule30.BobbinLogicTailBoundaryGap

/-! Four states suffice without a delayed bit or a recharge selector.
Group commands into blocks of five ending at source phase four.
Two complete low blocks arm the next high. Its insertion goes immediately
before its ordinary offspring. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev Mode := Fin 4

/-- 0 armed, 1 clean prefix after dirty, 2 clean prefix after clean,
3 already saw a high in the current block. -/
def table (p : Digit) (b : Bool) (s : Mode) : Mode :=
  if b then if p=4 then 1 else 3
  else if p=4 then [0,2,0,1][s.val]! else s

structure Control where
  pos : Digit
  mode : Mode
  pc : PC
deriving Repr, DecidableEq

def pad (i : PC) : Word := List.replicate (15+(delta i).val) false

def tick (c : Control) (b : Bool) : Control :=
  ⟨c.pos+1,table c.pos b c.mode,if b && decide (c.mode=0) then c.pc+1 else c.pc⟩

def emit (c : Control) (b : Bool) : Word :=
  if b then (if c.mode=0 then pad c.pc else [])++birth c.pos else []

def flag (c : Control) (b : Bool) : Bool :=
  decide (b=true ∧ c.mode=0 ∧ c.pc=1 ∧ c.pos≠1)

abbrev Cell := Control × Word

def next : Cell → Cell
  | (c,[]) => (c,[])
  | (c,b::w) => (tick c b,w++emit c b)

def read : Cell → Bool
  | (_,[]) => false
  | (c,b::_) => flag c b

def run (x : Cell) : Nat → Cell
  | 0 => x
  | n+1 => run (next x) n

theorem run.add (x : Cell) (m n : Nat) : run x (m+n)=run (run x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,run]
  | succ m ih => rw [Nat.succ_add,run,ih];rfl

def Quiet (x : Cell) (n : Nat) := ∀t,t<n → read (run x t)=false

theorem Quiet.add {x : Cell} {m n : Nat} (a : Quiet x m) (b : Quiet (run x m) n) :
    Quiet x (m+n) := by
  intro j l
  by_cases g : j<m
  · exact a j g
  rw [show j=m+(j-m) by omega,run.add]
  exact b _ (by omega)

theorem Quiet.step {x : Cell} {n : Nat} (a : read x=false) (b : Quiet (next x) n) :
    Quiet x (n+1) := by
  intro t l
  cases t with
  | zero => exact a
  | succ j => exact b _ (by omega)

def agrees (p : Digit) (s : Mode) (z : Nat) : Bool :=
  decide ((z=10 ↔ s=0) ∧ (s=1 → p.val≤z) ∧ (s=2 → p.val+5≤z))

theorem compatible (p : Digit) (s : Mode) (z : Nat) (b : Bool)
    (h : z≤10) (a : agrees p s z=true) (l : edge z b=false) :
    agrees (p+1) (table p b s) (rise z b)=true := by
  have r : ∀p : Digit,∀s : Mode,∀z : Fin 11,∀b : Bool,
      agrees p s z.val=true → edge z.val b=false →
      agrees (p+1) (table p b s) (rise z.val b)=true := by decide +kernel
  exact r p s ⟨z,by omega⟩ b a l

def pending (s : Mode) (i : PC) := if s=0 then pad i else []
def index (s : Mode) (i : PC) := if s=0 then i+1 else i

/-- Processing the payload inserts the pending pad once at the
first high. All later highs in the payload remain ordinary. -/
theorem payload {w : Word} {z t : Nat} (h : test z w=(t,true)) (l : t<10)
    (u : Word) (p : Digit) (s : Mode) (i : PC) (k : z≤10) (e : agrees p s z=true) :
    ∃d,run (⟨p,s,i⟩,w++u) w.length=
      (⟨(scan p w).write,d,index s i⟩,u++pending s i++children (scan p w).ones) := by
  induction w generalizing p s z i u with
  | nil =>
    have a : z=t := congrArg Prod.fst h
    have f : s≠0 := by
      simp only [agrees,decide_eq_true_eq] at e
      exact fun r => (show z≠10 by omega) (e.1.mpr r)
    exact ⟨s,by simp [run,index,pending,f,scan,children]⟩
  | cons b w ih =>
    simp only [test,Prod.mk.injEq,Bool.and_eq_true] at h
    have no : edge z b=false := by simpa using h.2.1
    let c : Control := ⟨p,s,i⟩
    obtain ⟨d,g⟩ := ih (Prod.ext h.1 h.2.2) (u++emit c b) (p+1) (table p b s)
      (tick c b).pc (by cases b <;> simp [rise] <;> omega) (compatible _ _ _ _ k e no)
    refine ⟨d,?_⟩
    rw [List.length_cons,List.cons_append,run,next,List.append_assoc]
    change run (⟨p+1,table p b s,(tick c b).pc⟩,w++(u++emit c b)) _=_
    rw [g,scan]
    have q : table p b s=0 ↔ b=false ∧ s=0 := by
      have f := compatible _ _ _ _ k e no
      simp only [agrees,decide_eq_true_eq] at e f
      rw [←f.1,←e.1]
      cases b with
      | true => simp [rise]
      | false =>
        have : z≠9 := by simpa [edge] using no
        simp [rise];omega
    simp only [index,pending,q]
    cases b <;> by_cases a : s=0 <;>
      simp [index,pending,q,tick,c,a,emit,pre,children,List.append_assoc]

theorem guarded {w : Word} {z t : Nat} (h : test z w=(t,true))
    (u : Word) (p : Digit) (s : Mode) (i : PC) (k : z≤10) (e : agrees p s z=true)
    (g : s≠0 ∨ i≠1 ∨ (scan p w).ones.head?=some 1) :
    Quiet (⟨p,s,i⟩,w++u) w.length := by
  induction w generalizing p s z i u with
  | nil => intro j l;cases l
  | cons b w ih =>
    simp only [test,Prod.mk.injEq,Bool.and_eq_true] at h
    have no : edge z b=false := by simpa using h.2.1
    have a := compatible _ _ _ _ k e no
    rw [List.length_cons,List.cons_append]
    apply Quiet.step
    · cases b with
      | false => simp [read,flag]
      | true =>
        change s≠0 ∨ i≠1 ∨ some p=some (1 : Digit) at g
        rcases g with f|f|f
        · simp [read,flag,f]
        · simp [read,flag,f]
        · simp [read,flag,Option.some.inj f]
    · rw [next,List.append_assoc]
      apply ih (Prod.ext h.1 h.2.2) _ _ _ _ (by cases b <;> simp [rise] <;> omega) a
      cases b with
      | true => left;simp [table];split <;> decide
      | false =>
        rcases g with f|f|f
        · left
          simp only [agrees,decide_eq_true_eq] at a e
          have : z≠9 := by simpa [edge] using no
          have v : z≠10 := fun t => f (e.1.mp t)
          intro j
          have y := a.1.mpr j
          simp [rise] at y
          omega
        · exact Or.inr (Or.inl f)
        · exact Or.inr (Or.inr f)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
