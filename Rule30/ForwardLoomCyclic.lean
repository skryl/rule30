import Rule30.ForwardLoomLineAlarm
import Rule30.Plan.Pass

/-!
One decidable three-entry cyclic tag system. The phase of the first
unwritten symbol stays fixed modulo three. For this table, each input
symbol can be checked for a mark either on the initial pass or among
its children. All other children are closed under silent expansion.
-/
namespace Rule30.ForwardLoom.Latch.Cyclic
open CTS (Config next initial)

abbrev Word := List Bool

def entry (j : Fin 3) : Word :=
  if j.val=0 then [false,false,true] else
  if j.val=1 then [false,true,false,false,true,false] else []

def target : Plan.Target where
  prog := ⟨3,by decide,entry⟩
  mark := ⟨2,by decide⟩
  width := 6
  expands := by decide
  fits := by change ∀ i : Fin 3, (entry i).length≤6;decide

abbrev State := Config target.prog

def turn (j : Fin 3) : Fin 3 := ⟨(j.val+1)%3,by omega⟩
def move (j : Fin 3) (m : Nat) : Fin 3 := ⟨(j.val+m)%3,by omega⟩
def rear (c : State) := move c.phase c.tape.length

def risk (r j : Fin 3) := decide (j.val=2 ∨ j=r)

def scan (r : Fin 3) (j : Fin 3) : Word → Bool
  | [] => false
  | b::u => (b && risk r j) || scan r (turn j) u

def emit (j : Fin 3) (b : Bool) : Word := if b then entry j else []

def future (c : State) := scan (rear c) c.phase c.tape

def report (c : State) := Halts next target.marked c

variable {c : State} {r j : Fin 3} {b : Bool} {u v : Word}

theorem pop (j : Fin 3) (b : Bool) (u : Word) :
    next (p:=target.prog) ⟨j,b::u⟩=⟨turn j,u++emit j b⟩ := by
  cases b with
  | false => rw [emit,if_neg (by decide),List.append_nil];rfl
  | true => rfl

theorem rotate (j : Fin 3) (k : Nat) : move (turn j) k=move j (k+1) := by
  apply Fin.ext
  simp only [move,turn]
  omega

theorem start (j : Fin 3) : move j 0=j := by
  apply Fin.ext
  simp [move,Nat.mod_eq_of_lt j.isLt]

theorem steady (c : State) : rear (next c)=rear c := by
  obtain ⟨j,w⟩ := c
  cases w with
  | nil => rfl
  | cons b u =>
    rw [pop]
    change move (turn j) (u++emit j b).length=move j (b::u).length
    rw [List.length_append,List.length_cons,←rotate]
    have e : (emit j b).length%3=0 := by
      exact (show ∀ i : Fin 3, ∀ a : Bool, (emit i a).length%3=0 by decide) j b
    apply Fin.ext
    simp only [move]
    omega

theorem scan_append (r j : Fin 3) (u v : Word) :
    scan r j (u++v)=(scan r j u || scan r (move j u.length) v) := by
  induction u generalizing j with
  | nil => simp [start,scan]
  | cons b u ih => rw [List.cons_append,scan,scan,ih,List.length_cons,rotate,Bool.or_assoc]

private theorem children : ∀ r j : Fin 3, ∀ b : Bool, (j.val≠2 ∨ b=false) →
    scan r r (emit j b)=(b && risk r j) := by decide +kernel

theorem invariant (h : ¬target.marked c) : future (next c)=future c := by
  rw [future,steady,future]
  obtain ⟨j,w⟩ := c
  cases w with
  | nil => rfl
  | cons b u =>
    have e : j.val≠2 ∨ b=false := by
      by_cases l : j.val=2
      · right
        cases b
        · rfl
        exact False.elim (h ⟨Fin.ext l,rfl⟩)
      exact .inl l
    rw [pop]
    change scan (move j (u.length+1)) (turn j) (u++emit j b)=
      scan (move j (u.length+1)) j (b::u)
    rw [scan_append,rotate,children _ _ _ e,scan,Bool.or_comm]

private theorem active (h : target.marked c) : future c=true := by
  obtain ⟨j,w⟩ := c
  cases w with
  | nil => exact False.elim (by have z : (none : Option Bool)=some true := h.2;contradiction)
  | cons a w =>
    have z : j=target.mark := h.1
    have f : a=true := Option.some.inj h.2
    subst j a
    rfl

theorem sound (h : report c) : future c=true := by
  obtain ⟨k,d⟩ := h
  induction k generalizing c with
  | zero => exact active d
  | succ k ih =>
    by_cases e : target.marked c
    · exact active e
    rw [←invariant e]
    exact ih d

private theorem later (h : report (next c)) : report c := by
  obtain ⟨k,d⟩ := h
  exact ⟨k+1,d⟩

/-- A marked one in a known suffix remains reachable after any
number of preceding letters. Those letters can append arbitrary data. -/
private theorem delayed (j : Fin 3) (u v : Word)
    (h : ∀ z : Word, report ⟨move j u.length,v++z⟩) :
    report ⟨j,u++v⟩ := by
  induction u generalizing j v with
  | nil => simpa [start] using h []
  | cons a u ih =>
    apply later
    rw [List.cons_append,pop,List.append_assoc]
    apply ih
    intro z
    rw [List.append_assoc,rotate]
    exact h _

private theorem child (j : Fin 3) (lo : j.val≠2) : ∀ z : Word, report ⟨j,entry j++z⟩ := by
  obtain ⟨j,hj⟩ := j
  change j≠2 at lo
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · intro z; exact ⟨2,rfl,rfl⟩
  · intro z; exact ⟨1,rfl,rfl⟩

private theorem reach (h : scan (move j (u++v).length) j u=true) : report ⟨j,u++v⟩ := by
  induction u generalizing j v with
  | nil => contradiction
  | cons a u ih =>
    rw [scan,Bool.or_eq_true,Bool.and_eq_true] at h
    rw [List.cons_append]
    rcases h with ⟨rfl,g⟩|g
    · rw [risk,decide_eq_true_eq] at g
      rcases g with e|e
      · exact ⟨0,Fin.ext e,rfl⟩
      by_cases done : j.val=2
      · exact ⟨0,Fin.ext done,rfl⟩
      apply later
      rw [pop]
      apply delayed
      rw [rotate]
      rw [List.cons_append,List.length_cons] at e
      rw [←e]
      exact child j done
    apply later
    rw [pop,List.append_assoc]
    apply ih
    have e := steady (⟨j,a::(u++v)⟩ : State)
    rw [pop,List.append_assoc] at e
    change move (turn j) (u++(v++emit j a)).length=move j (a::(u++v)).length at e
    rw [e]
    exact g

theorem reaches (c : State) : report c ↔ future c=true := by
  refine ⟨sound,?_⟩
  obtain ⟨j,w⟩ := c
  intro h
  have q : scan (move j (w++[]).length) j w=true := by simpa using h
  simpa using reach (u:=w) (v:=[]) q

end Rule30.ForwardLoom.Latch.Cyclic
