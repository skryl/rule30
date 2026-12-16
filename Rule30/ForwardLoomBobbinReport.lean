import Rule30.ForwardLoomBobbinRearm

/-! Every input and computed gate bit is used by a high ordinary
source command. It appends P for false or Y for true, with the
freshly generated head restored for the following bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)

def front (s : State) (r : Digit) := ∃xs,s.ones=r::xs

theorem front.move {s : State} {r p : Digit} (v : front s r)
    (g : (put s.write r).head?=some p) : front (turn s) p := by
  obtain ⟨xs,e⟩ := v
  rw [front,turn,e,send.cons]
  cases a : put s.write r with
  | nil => rw [a] at g;contradiction
  | cons q qs =>
    rw [a] at g
    have f : q=p := Option.some.inj g
    subst q
    exact ⟨_,rfl⟩

theorem renew {s : State} (q : front s 0) (x : Bool)
    (f : s.write=value x) (i : (turn s).write=4) (j : (turn (turn s)).write=3) :
    front (turn (turn (turn s))) 0 := by
  have h : front (turn s) (value x) := q.move (by rw [f];rfl)
  have g : front (turn (turn s)) (if x then 1 else 4) :=
    h.move (by rw [i];cases x <;> rfl)
  exact g.move (by rw [j];cases x <;> rfl)

theorem repeated (s : State) (u : Word) (f : front s 0)
    (e : history s (signals u).length=signals u)
    (i : Nat) (l : i<u.length) :
    front (turns s (3*i)) 0 ∧ (turns s (3*i)).write=value u[i] := by
  induction u generalizing s i with
  | nil => contradiction
  | cons x u ih =>
    rw [signals,List.length_cons,List.length_cons,List.length_cons,history,history,history,
      List.cons.injEq,List.cons.injEq,List.cons.injEq] at e
    obtain ⟨a,b,c,t⟩ := e
    cases i with
    | zero => exact ⟨f,a⟩
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm _ 3,turns.add]
      exact ih _ (renew f x a b c) t i (by simpa using l)

def runTape (u : Word) (gs : List Gate) := place (signalPlan u gs)

def slot (i : Nat) := 2+(1+3*i)

def date (u : Word) (gs : List Gate) (i : Nat) := stamp (runTape u gs) (slot i+1)

theorem ready (u : Word) (gs : List Gate) (i : Nat) (l : i<(result u gs).length) :
    let s := read (runTape u gs) (stamp (runTape u gs) (slot i))
    front s 0 ∧ s.write=value (result u gs)[i] := by
  let z : State := ⟨0,signalPlan u gs⟩
  have b : front (turn z) 0 := front.move (s:=z) (r:=0) (first u gs) rfl
  obtain ⟨p,h⟩ := signalTrace u gs
  have g := path z _ p h
  rw [history,List.cons.injEq] at g
  dsimp only
  rw [exact,slot,turns.add,runTape,place.ok,turns.add _ 1]
  exact repeated _ _ b g.2 i l

theorem generated (u : Word) (gs : List Gate) (i : Nat) (l : i<(result u gs).length) :
    phase (date u gs i)=value (result u gs)[i] ∧
    ∃ys,line source (runTape u gs) (date u gs i)=P++ys := by
  obtain ⟨⟨xs,g⟩,e⟩ := ready u gs i l
  rw [date,stamp,←scan.write,←read,produced,g,children,List.flatMap_cons]
  exact ⟨e,_,rfl⟩

def write (x : Bool) := if x then Y else P

theorem command (u : Word) (gs : List Gate) (i : Nat) (l : i<(result u gs).length) :
    let t := date u gs i
    let w := runTape u gs
    let x := (result u gs)[i]
    phase t=value x ∧
      ∃ys,line source w t=true::ys ∧ line source w (t+1)=ys++write x := by
  obtain ⟨e,ys,h⟩ := generated u gs i l
  refine ⟨e,_,h,?_⟩
  dsimp only
  have r : table source (date u gs i)=write (result u gs)[i] := by
    change birth (phase _)=_
    rw [e]
    cases (result u gs)[i] <;> rfl
  rw [tick,h,r]
  rfl

theorem fresh (u : Word) (gs : List Gate) (i j : Nat)
    (a : i<j) (l : j<(result u gs).length) : date u gs i+5≤date u gs j := by
  let w := runTape u gs
  have m (t n : Nat) : stamp w t≤stamp w (t+n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [Nat.add_succ,stamp];omega
  have b : stamp w (slot i+1+1)≤date u gs j := by
    have f := m (slot i+1+1) (slot j+1-(slot i+1+1))
    rw [Nat.add_sub_of_le (by unfold slot;omega)] at f
    exact f
  obtain ⟨ys,h⟩ := (generated u gs i (by omega)).2
  rw [stamp] at b
  change date u gs i+(line source (runTape u gs) (date u gs i)).length≤_ at b
  rw [h,List.length_append,show P.length=5 from rfl] at b
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Action
