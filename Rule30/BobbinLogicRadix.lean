import Rule30.BobbinLogicEnergy

/-! A register is an arbitrary unary repetition with arbitrary flanks.
All repeated blocks evolve alike until the block first changes its
outgoing cursor. This applies to the genuine autonomous sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (rep)
open Branch (sec Quiet jump)
open Energy (threes mass)
set_option Elab.async false

structure Register where
  write : Digit
  left : Tape
  block : Tape
  right : Tape

def input (x : Register) (n : Nat) : State :=
  ⟨x.write,x.left++rep x.block n++x.right⟩

def entry (x : Register) : Digit := (send x.write x.left).write

def step (x : Register) : Register :=
  ⟨(send (entry x) x.right).write,sec x.left x.write,
   sec x.block (entry x),sec x.right (entry x)⟩

def orbit (x : Register) : Nat → Register
  | 0 => x
  | t+1 => step (orbit x t)

def Before (x : Register) (t : Nat) := ∀i,i<t → Quiet (orbit x i).block
def Fires (x : Register) (t : Nat) := Before x t ∧ ¬Quiet (orbit x t).block

theorem transparent {w : Tape} : Quiet w ↔ jump w=0 := by
  constructor
  · intro h
    have e := h 0
    rw [Affine.endAt,(show ∀x : Digit,0+x=x by decide)] at e
    exact e
  intro e i
  unfold jump at e
  rw [Affine.endAt,e,(show ∀x : Digit,x+0=x by decide)]

theorem quietTurn (x : Register) (a : Quiet x.block) (n : Nat) :
    turn (input x n)=input (step x) n := by
  change send x.write (x.left++rep x.block n++x.right)=_
  rw [List.append_assoc,send.append,send.append,(a.rep n) _]
  have c : (send (entry x) (rep x.block n)).ones=rep (sec x.block (entry x)) n :=
    Branch.sec.rep a n _
  change pre (sec x.left x.write)
    (pre (send (entry x) (rep x.block n)).ones (send (entry x) x.right))=_
  rw [c,←pre.assoc]
  rfl

variable {x : Register} {t u : Nat}

theorem Before.earlier (h : Before x t) (a : u≤t) : Before x u :=
  fun i l => h i (Nat.lt_of_lt_of_le l a)

theorem Before.actual (h : Before x t) (n : Nat) :
    turns (input x n) t=input (orbit x t) n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [turns,orbit,ih (h.earlier (Nat.le_succ _)),quietTurn _ (h _ (Nat.lt_succ_self _))]

theorem emptyCopies (w : Tape) (n : Nat) (p : 0<n) : rep w n=[] ↔ w=[] := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [rep,List.append_eq_nil_iff]
    exact ⟨And.left,by rintro rfl;exact ⟨rfl,by induction n <;> simp_all [rep]⟩⟩

theorem emptyInput (x : Register) (n : Nat) (p : 0<n) :
    (input x n).ones=[] ↔ x.left=[] ∧ x.block=[] ∧ x.right=[] := by
  simp only [input,List.append_eq_nil_iff,emptyCopies _ n p,and_assoc]

theorem Before.together (h : Before x t) (m n : Nat) (a : 0<m) (b : 0<n) :
    (turns (input x m) t).write=(turns (input x n) t).write ∧
    ((turns (input x m) t).ones=[] ↔ (turns (input x n) t).ones=[]) := by
  rw [h.actual,h.actual,emptyInput _ m a,emptyInput _ n b]
  exact ⟨rfl,Iff.rfl⟩

theorem Before.verdict (h : ∀t,Before x t) (m n : Nat) (a : 0<m) (b : 0<n) :
    drains (input x m) ↔ drains (input x n) := by
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t,((h t).together m n a b).2.mp e⟩
  rintro ⟨t,e⟩
  exact ⟨t,((h t).together m n a b).2.mpr e⟩

theorem first (x : Register) (t : Nat) (h : ¬Quiet (orbit x t).block) :
    ∃u,u≤t ∧ Fires x u := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases y : ∃i,i<t ∧ ¬Quiet (orbit x i).block
    · obtain ⟨i,e,d⟩ := y
      obtain ⟨u,p,g⟩ := ih i e d
      exact ⟨u,by omega,g⟩
    exact ⟨t,Nat.le_refl _,fun i a => Classical.byContradiction (fun z => y ⟨i,a,z⟩),h⟩

theorem dichotomy (x : Register) : (∀t,Before x t) ∨ ∃t,Fires x t := by
  by_cases p : ∃i,¬Quiet (orbit x i).block
  · obtain ⟨i,a⟩ := p
    obtain ⟨t,_,h⟩ := first x i a
    exact Or.inr ⟨t,h⟩
  exact Or.inl (fun _ i _ => Classical.byContradiction (fun z => p ⟨i,z⟩))

theorem necessary (x : Register) (m n : Nat) (a : 0<m) (b : 0<n)
    (h : drains (input x m)) (g : ¬drains (input x n)) : ∃t,Fires x t := by
  rcases dichotomy x with p|p
  · exact (g ((Before.verdict p m n a b).mp h)).elim
  exact p

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
