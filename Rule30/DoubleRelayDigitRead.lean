import Rule30.DoubleRelayDigitWire

/-!
A reader for arbitrary arithmetic tables. Only the geometry of the
remaining unary transfer is needed. At checkpoints it reads two
adjacent physical sites, at most 129 ticks ahead. In particular it
takes neither the table nor the previous label as an argument.
-/
namespace Rule30.Two.RelayDigit
open Feedback.Five (Device)

def find (t : Nat) : Line → Option (Config PC)
  | [] => none
  | (i,c)::xs => if t=i then some c else find t xs

def checkpoint (p : Table) (j : Job) (q : Label) (t : Nat) :=
  if t=0 then some (j.source q) else find t (trace p j q)

def neutral : Table := ⟨fun q _ => q,fun _ => false⟩

variable {p : Table} {j : Job} {q : Label} {d t : Nat} {x z : Row}

private theorem independent (p : Table) (j : Job) (q : Label) (t : Nat) (h : j.done=false) :
    checkpoint neutral j q t=checkpoint p j q t := by
  rcases q with ⟨g,c⟩
  cases j
  case' load x y => cases x <;> cases y
  case' pair n u => rcases n with _|(_|n)
  all_goals cases c
  all_goals simp [Job.done,checkpoint,trace,Job.source,Job.times,entry,labels,
    Two.step,program,Bool.toNat] at h ⊢

private theorem finished (p : Table) (j : Job) (q : Label) (l : j.done=true) (h : t≠0) :
    checkpoint p j q t=if t=1 then some (finish p q) else none := by
  have e : j=.load 0 0 := by
    cases j
    case' load x y => cases x <;> cases y
    all_goals first | rfl | contradiction
  rw [e,checkpoint,if_neg h]
  rfl

private theorem late (p : Table) (j : Job) (q : Label) (h : 131<t) :
    checkpoint p j q t=none := by
  rcases q with ⟨g,c⟩
  cases j
  case' load x y => cases x <;> cases y
  case' pair n u => rcases n with _|(_|n)
  all_goals cases c
  all_goals
    simp [checkpoint,trace,Job.times,labels,find,show t≠0 by omega,
      show t≠1 by omega,show t≠2 by omega,show t≠130 by omega,show t≠131 by omega]

def unmask (j : Job) (q : Label) := match j.turn with
  | none => q
  | some b => twist b q

def inspect (j : Job) (z : Row) (c : Int) (t : Nat) :=
  if t=0 then some (j.source (probe z c))
  else if j.done then
    if t=1 then some ⟨if run z 129 (c-60+7) then PC.sink else PC.stop,0,0⟩ else none
  else if 131<t then none
  else
    let q := if t≤130 then probe (run z (130-t)) (c-60)
             else probe (run z (260-t)) (c-120)
    checkpoint neutral j (unmask j q) t

theorem Ready.read (a : Ready p j q d x) (l : t<j.duration ∨ j.done=true) :
    inspect j (run (board j d x) t) (center j d) t=checkpoint p j q t := by
  rw [inspect]
  split
  · rename_i e
    rw [e,run,a.observe,checkpoint,if_pos rfl]
  rename_i e
  split
  · rename_i f
    rw [finished p j q f e]
    split
    · rename_i g
      rw [g,← run_add,show 1+129=130 from rfl,a.final f]
      unfold finish endPC;cases p.accept q <;> rfl
    rfl
  rename_i f
  have u : j.done=false := by simpa using f
  split
  · exact (late p j q (by assumption)).symm
  have v : t<j.duration := l.resolve_right f
  dsimp only
  split
  · rename_i w
    rw [← run_add,show t+(130-t)=130 by omega]
    cases b : j.turn with
    | none => rw [a.idle u b,unmask,b];exact independent _ _ _ _ u
    | some r =>
      rw [(a.decision u b).1,unmask,b]
      exact (congrArg (fun k => checkpoint neutral j k t) (cancel r q)).trans (independent _ _ _ _ u)
  rename_i w
  rw [← run_add,show t+(260-t)=260 by omega]
  cases b : j.turn with
  | none => rw [Job.duration,b] at v;change t<130 at v;omega
  | some r =>
    rw [(a.decision u b).2,unmask,b]
    exact (congrArg (fun k => checkpoint neutral j k t) (cancel r q)).trans (independent _ _ _ _ u)

def currentAt (z : Row) (d : Nat) (j : Job) (t : Nat) : Option (Config PC) :=
  if _h : j.done=false ∧ j.duration≤t then currentAt z d j.next (t-j.duration)
  else inspect j z (center j d) t
termination_by j.rank
decreasing_by exact j.decreases _h.1

def expected (p : Table) (j : Job) (q : Label) (t : Nat) : Option (Config PC) :=
  if _h : j.done=false ∧ j.duration≤t then expected p j.next (j.apply p q) (t-j.duration)
  else checkpoint p j q t
termination_by j.rank
decreasing_by exact j.decreases _h.1

theorem Ready.exact {j : Job} {q : Label} {x : Row} (a : Ready p j q d x) (t : Nat) :
    currentAt (run (board j d x) t) d j t=expected p j q t := by
  rw [currentAt,expected]
  split
  · rename_i h
    have r : run (board j d x) t=
        run (board j.next d (Recurrent.frame x (command p j).cost)) (t-j.duration) := by
      rw [← shift p h.1,← run_add,show j.duration+(t-j.duration)=t by omega]
    rw [r]
    exact (a.next h.1).exact _
  rename_i h
  exact a.read (by cases u : j.done <;> simp_all <;> omega)
termination_by j.rank
decreasing_by apply j.decreases; simp_all

end Rule30.Two.RelayDigit
