import Rule30.ForwardLoomBobbinCloneMeter

/-! One generation of the surplus queue consumes exactly its
current contents. Advancing a single letter before this generation
is equivalent to consuming all descendants of the letter after it.
Hence a bound in full generations survives an arbitrary number of
single-letter moves. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
open Action (act below)
set_option Elab.async false

def advance (v : Node) := arc v.1 v.2

def gen (v : Node) : Nat → Node
  | 0 => v
  | n+1 => gen (advance v) n

theorem gen.add (v : Node) (n m : Nat) : gen v (n+m)=gen (gen v n) m := by
  induction n generalizing v with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,gen,ih];rfl

theorem consume (v : Node) : run v v.2.length=advance v := by
  obtain ⟨s,w⟩ := v
  have h := eaten s w []
  rw [List.append_nil,List.nil_append,←arc_eq] at h
  exact h

theorem commute (v : Node) : ∃n, advance (step v)=run (advance v) n := by
  rcases v with ⟨s,_|⟨r,w⟩⟩
  · exact ⟨0,rfl⟩
  refine ⟨(below [r] s).length,?_⟩
  rw [step_eq,advance,advance]
  simp only [arc_eq]
  rw [show r::w=[r]++w from rfl,Action.append [r] w,below.product [r] w,eaten,
    Action.append,below.product]

variable {v : Node} {k : Nat}

theorem Ready.advance (h : Ready v) : Ready (advance v) := by
  rw [←consume];exact h.persists _

theorem Ready.grows (h : Ready v) (n : Nat) : Ready (gen v n) := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih => exact ih h.advance

theorem carry (h : Ready (gen v k)) : Ready (gen (step v) k) := by
  induction k generalizing v with
  | zero => exact Ready.more h
  | succ k ih =>
    rw [gen] at h ⊢
    obtain ⟨n,e⟩ := commute v
    rw [e]
    clear e
    induction n with
    | zero => exact h
    | succ n hn => exact ih hn

theorem reaches (h : Ready (gen v k)) : Reaches v := by
  induction k generalizing v with
  | zero => exact ⟨0,h⟩
  | succ k ih =>
    obtain ⟨n,e⟩ := ih (v:=advance v) h
    exact ⟨v.2.length+n,by rw [run_add,consume];exact e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Clone
