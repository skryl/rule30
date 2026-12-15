import Rule30.ForwardLoomBraidLogic

/-! Any finite sequence of later operations. Both old-bit settings
receive the same initial control. Nothing intervenes during the run. -/
namespace Rule30.ForwardLoom.Braid
open Routing.Op (LeftEq)

abbrev Code := List (Key × Bool)

def controls (y : Row) : Code → Row
  | [] => y
  | (f,v)::rest => (gate f v).load (controls y rest)

def execute (q : State) : Code → State
  | [] => q
  | (f,v)::rest => execute ⟨evaluate f q.latch q.pin,true,false,v⟩ rest

def chain (x : Row) (n : Nat) := view (run x (12*n)) (-10*↑n)

theorem chainStep (x : Row) (k : Nat) : chain x (k+1)=chain (operate x) k := by
  funext i
  rw [chain,chain,operate,view_run,view,view,view,←run_add]
  congr 1 <;> omega

theorem continueFrom (c : Code) {x y : Row} {a o b : Bool}
    (l : LeftEq x (controls y c)) (h : Block x ⟨a,o,false,b⟩) :
    LeftEq (chain x c.length) y ∧ Block (chain x c.length) (execute ⟨a,o,false,b⟩ c) := by
  induction c generalizing x a o b with
  | nil =>
    have e : chain x ([] : Code).length=x := by funext i;simp [chain,view,run]
    rw [e]
    exact ⟨l,h⟩
  | cons k r ih =>
    obtain ⟨f,v⟩ := k
    rw [List.length_cons,chainStep,execute]
    rw [controls] at l
    obtain ⟨u,w⟩ := compute l h
    exact ih u w

theorem result (s : Program) (a : Bool) (k : Nat) (f : Key) (v : Bool)
    (c : Code) (y : Row) :
    let x := launch s a k (controls y ((f,v)::c))
    let q := execute ⟨evaluate f a (s k),true,false,v⟩ c
    let z := view (run x (32*k+20+12*c.length)) (-24*↑k-16-10*↑c.length)
    LeftEq z y ∧ Block z q := by
  obtain ⟨l,h⟩ := fire s a k f v (controls y c)
  let x := launch s a k (controls y ((f,v)::c))
  have e : chain (operate (frame x (4*k+1))) c.length=
      view (run x (32*k+20+12*c.length)) (-24*↑k-16-10*↑c.length) := by
    funext i
    rw [chain,operate,frame,view_run,view_run,view_run,view,view,view,view,
      ←run_add,←run_add,origin]
    congr 1 <;> omega
  dsimp only
  rw [←e]
  exact continueFrom c l h

theorem Block.pinEdit {x : Row} {a o m b : Bool} (h : Block x ⟨a,o,m,b⟩) (v : Bool) :
    Block (edit x 0 v) ⟨a,o,m,v⟩ := by
  have d : ∀u z t r w : Bool,∀i : Fin 9,
      (State.word ⟨u,z,t,w⟩).testBit i.val=
      if i.val=0 then w else (State.word ⟨u,z,t,r⟩).testBit i.val := by decide +kernel
  intro i l
  have e := d a o m b v ⟨i,l⟩
  simp only at e
  rw [e,h i l,edit]
  split <;> split <;> first | rfl | omega

theorem changed (s : Program) (a : Bool) (k : Nat) (f : Key) (v w : Bool)
    (c : Code) (y : Row) :
    let x := launch s a k (controls y ((f,v)::c))
    let q := execute ⟨evaluate f a w,true,false,v⟩ c
    let z := chain (edit (frame x (4*k+1)) 0 w) (c.length+1)
    LeftEq z y ∧ Block z q := by
  obtain ⟨l,o,h⟩ := ready s a k (controls y ((f,v)::c))
  exact continueFrom ((f,v)::c)
    (fun i u => (if_neg (show (0:Int)≠i by omega)).trans (l i u)) (h.pinEdit w)

end Rule30.ForwardLoom.Braid
