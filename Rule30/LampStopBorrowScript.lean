import Rule30.LampStopBorrowCommand

/-!
A single control register drives a sequence of fresh operands.
Subtraction hands its actual final borrow to the next instruction.
Boolean instructions combine that register with a literal.
-/
namespace Rule30.LampStop.Borrow.Script
open Diagonal (Digit)
open Command (Op gate)

inductive Job where
  | sub (w : List Bool)
  | op (k : Op) (q : Bool)

def Job.code : Job → List Digit
  | .sub w => Single.program w
  | .op k q => Command.code k q

def Job.value (g : Bool) : Job → Bool
  | .sub w => last g w
  | .op k q => gate k g q

def Job.ticks : Job → Nat
  | .sub w => 3*w.length
  | .op _ _ => 7

def code (v : List Job) := v.flatMap Job.code

def ticks : List Job → Nat
  | [] => 0
  | a::v => a.ticks+ticks v

def value : Bool → List Job → Bool
  | g,[] => g
  | g,a::v => value (a.value g) v

def load (j : Int) (x : Row) (g : Bool) (v : List Job) :=
  setup j x (false,g) (code v)

@[simp] theorem code_cons (a : Job) (v : List Job) : code (a::v)=a.code++code v := rfl

@[simp] theorem code_append (u v : List Job) : code (u++v)=code u++code v := by
  simp [code]

@[simp] theorem size (v : List Job) : (code v).length=ticks v := by
  induction v with
  | nil => rfl
  | cons a v ih => cases a <;> simp [Job.code,Job.ticks,ticks,ih]

theorem ticks_append (u v : List Job) : ticks (u++v)=ticks u+ticks v := by
  rw [←size,code_append,List.length_append,size,size]

theorem value_append (g : Bool) (u v : List Job) :
    value g (u++v)=value (value g u) v := by
  induction u generalizing g with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,value,ih,value]

theorem loaded (j : Int) (x : Row) (g : Bool) (v : List Job) :
    Port (load j x g v) j g (code v) := Port.load _ _ _ _

theorem finite (j : Int) (x : Row) (g : Bool) (v : List Job) (i : Int)
    (h : i<j-2*↑(ticks v) ∨ j+1<i) : load j x g v i=x i :=
  outside j x _ _ i (by rw [size];exact h)

theorem job_finish (g : Bool) (a : Job) :
    finish (false,g) a.code=(false,a.value g) := by
  cases a with
  | sub w => exact single_finish g w
  | op k q => exact Command.correct k g q

theorem finish_append (d : Digit) (a b : List Digit) :
    finish d (a++b)=finish (finish d a) b := by
  induction a generalizing d with
  | nil => rfl
  | cons q a ih => rw [List.cons_append,finish,ih,finish]

theorem script_finish (g : Bool) (v : List Job) :
    finish (false,g) (code v)=(false,value g v) := by
  induction v generalizing g with
  | nil => rfl
  | cons a v ih => rw [code_cons,finish_append,job_finish,ih,value]

variable {x : Row} {j : Int} {g : Bool} {u v : List Job}

theorem reach (a : Port x j g (code (u++v))) :
    Port (run x (ticks u)) (j-↑(ticks u)) (value g u) (code v) := by
  rw [code_append] at a
  simpa only [size] using a.follow (script_finish g u)

theorem final (a : Port x j g (code v)) :
    run x (ticks v) (j-↑(ticks v)+1)=value g v := by
  have r : Port x j g (code (v++[])) := by simpa using a
  exact (reach r).state

/-- Every cut in the same ordinary orbit contains a complete, correctly
initialized suffix, even when the prefix has generated many borrows. -/
theorem suffix (j : Int) (x : Row) (g : Bool) (u v : List Job) :
    let y := run (load j x g (u++v)) (ticks u)
    let p := j-↑(ticks u)
    y=load p y (value g u) v ∧ y (p+1)=value g u :=
  ⟨(reach (loaded j x g (u++v))).exact,(reach (loaded j x g (u++v))).state⟩

theorem subtract {w : List Bool} (a : Port x j g (code (.sub w::v))) :
    Written x j 3 1 g w ∧
    Port (run x (3*w.length)) (j-↑(3*w.length:Nat)) (last g w) (code v) :=
  Port.subtract (v:=code v) a

theorem command {k : Op} {q : Bool} (a : Port x j g (code (.op k q::v))) :
    x (j-3)=q ∧ Port (run x 7) (j-7) (gate k g q) (code v) :=
  ⟨Command.read (v:=code v) a,Command.act (v:=code v) a⟩

theorem at_sub {w : List Bool} (a : Port x j g (code (u++.sub w::v))) :
    Written (run x (ticks u)) (j-↑(ticks u)) 3 1 (value g u) w :=
  (subtract (reach a)).1

theorem at_op {k : Op} {q : Bool} (a : Port x j g (code (u++.op k q::v))) :
    run x (ticks u) (j-↑(ticks u)-3)=q ∧
    run x (ticks u+7) (j-↑(ticks u)-7+1)=gate k (value g u) q := by
  rw [run_add]
  have h := command (reach a)
  exact ⟨h.1,h.2.state⟩

end Rule30.LampStop.Borrow.Script
