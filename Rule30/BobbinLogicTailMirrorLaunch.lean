import Rule30.BobbinLogicTailMirrorRead

/-! At every positive multiple of five ages a two-input release can
launch an arbitrary binary-source state. If either input is low the
same data stays in a live sector forever. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def idleAge (m : Nat) := 5*m+4
def duration (m : Nat) := 3*(idleAge m+1)+3
def emit (d : Digit) : Tape :=
  List.replicate ((d+3 : Digit).val) 0 ++ [2] ++ List.replicate (5-(d+3 : Digit).val) 0
def finish (q : Digit) : Tape := List.replicate ((q+4 : Digit).val+5) 0
def data (s : State) := s.ones.flatMap emit ++ finish s.write

theorem legal (s : State) : Over West (data s) := by
  apply Over.join
  · intro i h
    obtain ⟨d,_,e⟩ := List.mem_flatMap.mp h
    exact (show ∀d i,i∈emit d → West i by decide +kernel) d i e
  intro i h
  have g : i=0 := (List.mem_replicate.mp h).2
  exact .inl g

theorem active (s : State) : data s≠[] := by
  intro e
  have z := congrArg List.length (List.append_eq_nil_iff.mp e).2
  rw [finish,List.length_replicate,List.length_nil] at z
  omega

def lit (d : Digit) : Digit := if d=0 then 3 else 2

theorem ready (m : Nat) {w : Tape} (h : Over West w) :
    watch (idleAge m+1) 1 w=⟨1,w.map lit⟩ := by
  have e : 1+phase (idleAge m+1)=(1:Digit) := by
    have g : phase (idleAge m+1)=0 := Fin.ext (show (5*m+4+1)%5=0 by omega)
    rw [g];rfl
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [watch,e,ih (fun i t => h i (List.mem_cons_of_mem _ t))]
    rcases h d (List.mem_cons_self ..) with rfl|rfl <;> rfl

theorem build (p : Digit) (w : Tape) :
    send 1 ((w.flatMap emit++finish p).map lit)=⟨p,w⟩ := by
  induction w with
  | nil =>
    exact (show ∀p,send 1 ((finish p).map lit)=⟨p,[]⟩ by decide +kernel) p
  | cons d w ih =>
    rw [List.flatMap_cons,List.append_assoc,List.map_append,send.append]
    have e := (show ∀d,send 1 ((emit d).map lit)=⟨1,[d]⟩ by decide +kernel) d
    rw [e]
    exact congrArg (pre [d]) ih

theorem launch (s : State) (m : Nat) :
    turns (start (data s) (idleAge m) true true) (duration m)=s := by
  rw [duration,show 3*(idleAge m+1)+3=3*(idleAge m+1)+2+1 by omega,turns,
    result (legal s),ready m (legal s)]
  exact build s.write s.ones

def program (s : State) (m : Nat) (a b : Bool) : Word :=
  tape (data s) (idleAge m) a b

theorem raw (s : State) (m : Nat) :
    let u := program s m true true
    read u (stamp u (duration m))=s := by
  dsimp only
  rw [Fifo.exact,program,tape,Energy.install]
  exact launch s m

theorem gate (s : State) (m : Nat) (a b : Bool) :
    (∃t,line source (program s m a b) t=[]) ↔ a=true ∧ b=true ∧ drains s := by
  rw [Fifo.halt,program,tape,Energy.install]
  change drains (start (data s) (idleAge m) a b) ↔ _
  by_cases g : (a&&b)=false
  · exact iff_of_false (other (legal s) (active s) _ _ _ g)
      (fun ⟨r,t,_⟩ => by rw [r,t] at g;contradiction)
  have x : a=true ∧ b=true := Bool.and_eq_true _ _ |>.mp (by cases h : (a&&b) <;> simp_all)
  rw [x.1,x.2,Depth.drop _ (duration m),launch]
  simp

/-- The data installer accepts arbitrary binary initial words. -/
theorem binaryGate (w : Word) (m : Nat) (a b : Bool) :
    (∃t,line source (program (scan 0 w) m a b) t=[]) ↔
      a=true ∧ b=true ∧ ∃t,line source w t=[] := by
  rw [gate,Fifo.halt]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release
