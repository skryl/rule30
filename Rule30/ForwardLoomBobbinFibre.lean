import Rule30.ForwardLoomBobbinAction

/-! Compare two Bobbin FIFO sweeps to their own input.
At a cut, the two entering write phases are independent.
All coordinates are absolute one positions modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Fibre
open Action (act below)

abbrev Point := Digit × Digit
def pair (p : Point) : Tape := [p.1,p.2]
def target (b : Bool) : Point := if b then (4,3) else (3,4)
def letters (b : Bool) (i : Digit) := i != 3 && i != (if b then 2 else 0)
def finish (p : Point) (w : Tape) : Point :=
  ((send p.1 w).write,(send p.2 (send p.1 w).ones).write)
def output (p : Point) (w : Tape) := below w (pair p)
def step (p : Point) (r : Digit) := finish p [r]
def emit (p : Point) (r : Digit) := output p [r]

theorem unpack (p : Point) (w : Tape) : pair (finish p w)=act w (pair p) := rfl
theorem pack {p q : Point} (h : pair p=pair q) : p=q := by
  simpa [pair,Prod.ext_iff] using h

theorem next (p : Point) (w : Tape) (r : Digit) :
    finish p (w++[r])=step (finish p w) r := by
  apply pack
  rw [step,unpack,unpack,unpack,Action.append]

theorem more (p : Point) (w : Tape) (r : Digit) :
    output p (w++[r])=output p w++emit (finish p w) r := by
  rw [emit,output,output,output,unpack,Action.below.product]

theorem passive (b : Bool) (r : Digit) (a : letters b r=true) :
    step (target b) r=target b ∧ (emit (target b) r).all (letters b)=true := by
  decide +revert +kernel

theorem inverse (b : Bool) (p : Point) (r : Digit)
    (a : letters b r=true) (e : step p r=target b) :
    p=target b ∧ (emit p r).all (letters b)=true := by
  have u : p=target b := by rcases p with ⟨i,j⟩;decide +revert +kernel
  subst p
  exact ⟨rfl,(passive b r a).2⟩

theorem word (b : Bool) (u : Tape) (h : u.all (letters b)=true) :
    finish (target b) u=target b ∧
    output (target b) u=u.flatMap (emit (target b)) := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨f,g⟩ := ih h.2
    have t := congrArg pair (passive b a h.1).1
    rw [step,unpack] at t
    constructor
    · apply pack
      rw [unpack,show a::w=[a]++w by rfl,Action.append,t,←unpack,f]
    rw [List.flatMap_cons,output,show a::w=[a]++w by rfl,Action.below.product,t]
    exact congrArg (List.append _) g

theorem fibonacci :
    emit (4,3) 0=[0,1] ∧ emit (4,3) 1=[0] ∧ emit (4,3) 4=[0,4] ∧
    emit (3,4) 4=[4,1] ∧ emit (3,4) 1=[4] ∧ emit (3,4) 2=[1,2] := by decide

end Rule30.ForwardLoom.Bobbin.Fifo.Fibre
