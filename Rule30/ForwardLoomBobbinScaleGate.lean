import Rule30.ForwardLoomBobbinScaleFlow

/-! Two five-sweep phase sequences route arbitrary and independent
continuations. Each endpoint consumes both adapter words completely. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale
open Action (act below rep)

def west : Tape := [3,0,0,0,4,3,3,4,3,3,3,0,1,0,0,0,0,3,3,4,0,0,4,1,1,4,3,3,3,0,0,0,1,1,1]
def east : Tape := [1,1,0,0,0,3,1,2,2,2,2,3,1,1,1,0,0,0,0,3,1,1,1,1,2,1,1,1,1,0,1,2,3,3,3,3,4,0,0,1,0,0,0,3,1]
def inlet (b : Bool) : Tape := if b then [2,3,0,2,2] else [0,4,1,4,0]
def outlet (b : Bool) : Tape := if b then [1,2,1,0,2] else [4,1,4,0,0]
def middle5 (b : Bool) : Tape := List.replicate 5 (Exact.phaseOf b)
def key (p : Digit) (u : Tape) := Exact.key p ⟨p,u⟩
def fork (a b : Tape) := Exact.mux (key 1 a) (key 3 b)
def gate (a b : Tape) := west++fork a b++east

theorem adapter (b : Bool) :
    act west (inlet b)=middle5 b ∧ below west (inlet b)=[] ∧
    act east (middle5 b)=outlet b ∧ below east (middle5 b)=[] := by
  cases b <;> decide +kernel

theorem balanced {n : Nat} {p : Digit} {u v : Tape}
    (h : Exact.passes p n u v=true) :
    act u (List.replicate n p)=List.replicate n p ∧
    below u (List.replicate n p)=v := by
  induction n generalizing u with
  | zero =>
    rw [Exact.passes,beq_iff_eq] at h
    exact ⟨rfl,h⟩
  | succ n ih =>
    rw [Exact.passes.cons] at h
    rw [List.replicate_succ,act,below,h.1,(ih h.2).1,(ih h.2).2]
    exact ⟨rfl,rfl⟩

theorem selected (s : Bool) (a b : Tape) :
    act (fork a b) (middle5 s)=middle5 s ∧ below (fork a b) (middle5 s)=
    (if s then b else a) := by
  have h := balanced (Exact.select s (key 1 a) (key 3 b))
  have f : middle5 s=List.replicate 4 (Exact.phaseOf s)++[Exact.phaseOf s] := rfl
  have g : send (Exact.phaseOf s) (if s then key 3 b else key 1 a)=
      ⟨Exact.phaseOf s,if s then b else a⟩ := by
    cases s <;> exact Exact.unlock _ _
  rw [fork,f,Action.extend,Action.below.append,h.1,h.2,act,below,g]
  exact ⟨rfl,rfl⟩

theorem choose (s : Bool) (a b : Tape) :
    act (gate a b) (inlet s)=outlet s ∧
    below (gate a b) (inlet s)=(if s then b else a) := by
  obtain ⟨u,v,w,y⟩ := adapter s
  obtain ⟨i,j⟩ := selected s a b
  rw [gate,Action.append,Action.append,Action.below.product,Action.below.product,
    Action.append,u,i,v,w,y,j,List.nil_append,List.append_nil]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Scale
