import Rule30.ForwardLoomBobbinSpoolErase

/-! A single deletion of the generated high at any return reduces
the remaining right population by a quantity that doubles at least
once per further return. Both continuations keep the same clocks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool
open HiddenTile.Ivy.Fifo (Word line)
open Action (act below)

def hit (x : Word) (k : Nat) := stamp x (2+4*(k+1))
def spent (v t : Tape) (k : Nat) :=
  rest (eastAt v k) (below t (train k))
def loss (x : Word) (s : Nat) (y : Word) (m : Nat) :=
  let z := zeros s++y
  (∃a b,line Bobbin.source x s=a++true::b ∧ line Bobbin.source z s=a++false::b) ∧
  (read z (onwards z s (4*m))).ones.length+2^m≤(read x (onwards x s (4*m))).ones.length

variable {u v t : Tape} {n k m : Nat}

theorem hitTime (x : Word) (k : Nat) :
    hit x k=date x k+(line Bobbin.source x (date x k)).length := by
  rw [hit,show 2+4*(k+1)=2+(4*k+3)+1 by omega,stamp]
  rfl

theorem Ready.birth (g : Ready t n) (a : safe false u) (b : safe true v) (l : k<n) :
    let x := input (span u v++t)
    let s := hit x k
    phase s=4 ∧ line Bobbin.source x s=bumped (westAt u k) (spent v t k) := by
  let x := input (span u v++t)
  have h : (read x (date x k)).write=4 :=
    congrArg State.write (g.stages a b l (j:=3) (by decide))
  have q : phase (hit x k)=4 := by rw [hitTime,←scan.write,←read,h]
  exact ⟨q,(g.response a b l).2.1⟩

theorem Ready.missing (g : Ready t n) (a : safe false u) (b : safe true v) (l : k<n) :
    scan 4 (erased (westAt u k) (spent v t k))=
      entry (westAt u (k+1)) (expand (eastAt v k)) (below t (train (k+1))) := by
  have h := g.source a b (show k+1≤n by omega)
  rw [tape,←hit,read,(g.birth a b l).1,(g.birth a b l).2,view,entry,span,
    westAt,eastAt,east,List.append_assoc (west _++core),List.cons_append] at h
  have d := subtract _ _ _ (current a b k).2.1 h
  rw [entry,span,westAt,List.append_assoc (west _++core)]
  exact d

theorem Ready.loss (g : Ready t n) (a : safe false u) (b : safe true v)
    (l : k+1+m≤n) :
    let x := input (span u v++t)
    Spool.loss x (hit x k) (erased (westAt u k) (spent v t k)) m := by
  have r : k<n := by omega
  have h := g.later l
  have f := current a b (k+1)
  have e := g.source a b (show k+1≤n by omega)
  rw [tape,←hit,view] at e
  let x := input (span u v++t)
  let s := hit x k
  let w := erased (westAt u k) (spent v t k)
  have p := restart w s (4*m)
  have c : line Bobbin.source x s=bumped (westAt u k) (spent v t k) := (g.birth a b r).2
  obtain ⟨a',b',y,z⟩ := single (westAt u k) (spent v t k)
  refine ⟨⟨a',b',c.trans y,p.1.trans z⟩,?_⟩
  have l' : safe true (expand (eastAt v k)) := (expanded (current a b k).2.2).2.2
  rw [p.2,(g.birth a b r).1,g.missing a b r,h.run f.2.1 l' (Nat.le_refl _),
    follow,e,h.run f.2.1 f.2.2 (Nat.le_refl _)]
  exact gap _ _ _ _

theorem amplify (a : safe false u) (b : safe true v) (l : k+1+m≤n) :
    let x := board u v n
    loss x (hit x k) (erased (westAt u k) (spent v (reserve n) k)) m :=
  (prepared n).loss a b l

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
