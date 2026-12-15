import Rule30.WatchHeadCanalGridAlarm

/-! Each encoded letter drives three productive commands at phases
zero or one. The next generation has form 00b for every letter b.
The marked phase is two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
open Compass.Pulse (Word)

def prog : CTS.Program :=
  ⟨3,by decide,fun i => [decide (i.val≠0)]⟩
def goal : Plan.Target :=
  ⟨prog,⟨2,by decide⟩,2,by decide,fun _ => by change 1≤2;decide⟩
def block (b : Bool) := [true,false,false,true,false,false,!b,b,false]
def output : Word → Word
  | [] => []
  | b::w => [false,false,b]++output w
def input : Word → Word
  | [] => []
  | b::w => block b++input w
def initial := CTS.initial prog
def source (w : Word) := initial (input w)
def visit (v : Word) : CTS.Config prog := ⟨goal.mark,v⟩
def turn (m i : Nat) := 9*m+3*i+2
def marked (w : Word) := Halts CTS.next goal.marked (source w)
def grow (s : CTS.Config prog) := s.tape.head?=some true ∧ prog.rules s.phase≠[]
instance (s : CTS.Config prog) : Decidable (grow s) := by unfold grow;infer_instance

def tally (s : CTS.Config prog) : Nat → Nat
  | 0 => 0
  | k+1 => (if grow s then 1 else 0)+tally (CTS.next s) k

def quiet (s : CTS.Config prog) : Nat → Bool
  | 0 => true
  | k+1 => !s.tape.isEmpty && !(s.phase==goal.mark && s.tape.head?==some true) &&
      quiet (CTS.next s) k

def Span (s : CTS.Config prog) (k : Nat) (v : CTS.Config prog) (r : Nat) :=
  iterateSource CTS.next s k=v ∧ quiet s k=true ∧ tally s k=r

theorem join {x y z : CTS.Config prog} {a b u v : Nat}
    (h : Span x a y u) (e : Span y b z v) : Span x (a+b) z (u+v) := by
  refine ⟨by rw [Latch.Scan.add,h.1,e.1],?_,?_⟩
  · have t (w : CTS.Config prog) (r : Nat) :
        quiet w (r+b)=(quiet w r && quiet (iterateSource CTS.next w r) b) := by
      induction r generalizing w with
      | zero => simp [quiet,iterateSource]
      | succ r ih => rw [Nat.succ_add,quiet,ih,quiet,iterateSource];simp only [Bool.and_assoc]
    rw [t,h.1,h.2.1,e.2.1];rfl
  have t (w : CTS.Config prog) (r : Nat) :
      tally w (r+b)=tally w r+tally (iterateSource CTS.next w r) b := by
    induction r generalizing w with
    | zero => simp [tally,iterateSource]
    | succ r ih => rw [Nat.succ_add,tally,ih,tally,iterateSource,Nat.add_assoc]
  rw [t,h.1,h.2.2,e.2.2]

theorem passing {s : CTS.Config prog} {i k : Nat} (h : quiet s k=true) (hi : i<k) :
    ¬CTS.halted (iterateSource CTS.next s i) ∧ ¬goal.marked (iterateSource CTS.next s i) := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
      beq_iff_eq] at h
    cases i with
    | zero =>
      rw [iterateSource]
      exact ⟨fun q => by have e := h.1.1;rw [show s.tape=[] from q] at e;contradiction,
        fun q => by have e := h.1.2;simp [q.1,q.2] at e⟩
    | succ i => exact ih (s:=CTS.next s) h.2 (by omega : i<k)


theorem write (b : Bool) (v : Word) :
    Span (initial (block b++v)) 9 (initial (v++[false,false,b])) 3 := by
  cases b <;> simp [Span,initial,block,CTS.initial,iterateSource,quiet,tally,grow,CTS.next,
    goal,prog,List.append_assoc] <;> rfl

theorem generate (w v : Word) :
    Span (initial (input w++v)) (9*w.length) (initial (v++output w)) (3*w.length) := by
  induction w generalizing v with
  | nil => simp only [input,output,List.append_nil,List.nil_append];exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    have e := write b (input w++v)
    rw [List.append_assoc (input w)] at e
    have g := join e (ih (v++[false,false,b]))
    rw [List.append_assoc v] at g
    rw [input,output,List.append_assoc,List.length_cons,show 9*(w.length+1)=9+9*w.length by omega,
      show 3*(w.length+1)=3+3*w.length by omega]
    exact g

theorem generation (w : Word) :
    Span (source w) (9*w.length) (initial (output w)) (3*w.length) := by
  simpa [source] using generate w []

theorem size (w : Word) : (input w).length=9*w.length ∧ (output w).length=3*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => simp [input,block,output,ih];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
