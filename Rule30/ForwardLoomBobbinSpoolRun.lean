import Rule30.ForwardLoomBobbinSpool

/-! The input contains one working controller plus identical copies.
The reserve undoes its finite action on the sequence of entering
write positions. No table of per-sweep instructions is installed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool
open Action (act below rep)

def reserve (n : Nat) := Action.inv (4*n) core
def Ready (t : Tape) (n : Nat) := act t (train n)=link n
def westAt (u : Tape) : Nat → Tape
  | 0 => u
  | n+1 => west (westAt u n)
def eastAt (v : Tape) : Nat → Tape
  | 0 => v
  | n+1 => east (eastAt v n)
def entry (u v t : Tape) := State.mk 4 (span u v++t)
def view (u v t : Tape) (k : Nat) :=
  entry (westAt u k) (eastAt v k) (below t (train k))

variable {u v t : Tape} {n k : Nat}

theorem current (a : safe false u) (b : safe true v) (k : Nat) :
    below (span u v) (link k)=span (westAt u k) (eastAt v k) ∧
    safe false (westAt u k) ∧ safe true (eastAt v k) := by
  induction k with
  | zero => exact ⟨rfl,a,b⟩
  | succ k ih =>
    rw [link,rep.back,Action.below.append,←link,ih.1,(renew ih.2.1 ih.2.2).2]
    exact ⟨rfl,westSafe ih.2.1,eastSafe ih.2.2⟩

theorem coreAlone (n : Nat) : act core (link n)=train n := by
  have g := repeating (u:=[]) (v:=[]) rfl rfl n
  simpa [span] using g

theorem prepared (n : Nat) : Ready (reserve n) n := by
  have g := (Action.inverse core (link n) _ (size n)).1
  rwa [Action.append,coreAlone] at g

theorem Ready.prefix (g : Ready t n) (l : k≤n) : Ready t k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Ready,train,link,rep.add,rep.add,Action.extend] at g
  have z : (act t (rep pulse k)).length=(rep high k).length := by
    rw [Action.length]
    clear g l
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [rep,rep,List.length_append,List.length_append,ih]
      rfl
  exact (List.append_inj g z).1

theorem Ready.whole (g : Ready t n) (a : safe false u) (b : safe true v) :
    act (span u v++t) (link n)=link n := by
  rw [Action.append,repeating a b,g]

theorem full (n : Nat) : link n=List.replicate (4*n) 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [link,rep,←link,ih,Nat.mul_succ]
    rfl

theorem held {w : Tape} {m : Nat}
    (h : act w (List.replicate m 4)=List.replicate m 4) :
    turns ⟨4,w⟩ m=⟨4,below w (List.replicate m 4)⟩ := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,act,List.cons.injEq] at h
    have a : turns ⟨4,w⟩ 1=⟨4,(send 4 w).ones⟩ := by
      change send 4 w=_
      exact (congrArg (fun r => State.mk r (send 4 w).ones) h.1)
    rw [Nat.add_comm,turns.add,a,ih h.2,Nat.add_comm,
      List.replicate_succ,below]

theorem Ready.run (g : Ready t n) (a : safe false u) (b : safe true v) (l : k≤n) :
    turns (entry u v t) (4*k)=view u v t k := by
  have q := (g.prefix l).whole a b
  rw [full] at q
  rw [entry,held q,←full,Action.below.product,(current a b k).1,repeating a b]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
