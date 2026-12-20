import Rule30.BobbinLogicReturnReusableLink

/-! A source compiler with seven operations. Either guarded decrement
can return to its own test forever. The two-way tests can select
different continuations, including further guarded decrements. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
open Stack (Banks)
open Sample (Frame)
set_option Elab.async false

inductive Plan where
  | halt
  | incX (next : Plan)
  | incY (next : Plan)
  | decX (positive zero : Plan)
  | decY (positive zero : Plan)
  | guardX (positive : Plan)
  | guardY (positive : Plan)

/-- Guard instructions are ordinary CM2 tests with a back edge to
the same label on zero. -/
def machine : Plan → Two.Instr Plan
  | .halt => .halt
  | .incX r => .incX r
  | .incY r => .incY r
  | .decX n z => .decX n z
  | .decY n z => .decY n z
  | .guardX n => .decX n (.guardX n)
  | .guardY n => .decY n (.guardY n)

def build : Plan → Code
  | .halt => ordinary Latch.quit
  | .incX r => ordinary (Stack.putLeft true (start (build r)))
  | .incY r => ordinary (Stack.putRight true (start (build r)))
  | .decX n z => ordinary (Stack.readLeft (start (build z)) (start (build n)))
  | .decY n z => ordinary (Stack.readRight (start (build z)) (start (build n)))
  | .guardX n => left (build n)
  | .guardY n => right (build n)

def table : Sample.Store Plan where
  frame := fun q => (build q).frame
  delay := fun q b => match q with
    | .halt => 49
    | .guardX _ | .guardY _ => if b then 57 else 1
    | _ => 64

def state (q : Plan) := (build q).load

theorem incX (q : Plan) (x y : Nat) :
    turns (state (.incX q) x y) 65=state q (x+1) y := by
  have f : turns (state (.incX q) x y) 50=(ordinary (start (build q))).load (x+1) y :=
    Stack.writeLeft true _ (Stack.count x) (Stack.count y)
  rw [show 65=50+15 by rfl,turns.add,f,changeFormat]
  rfl

theorem incY (q : Plan) (x y : Nat) :
    turns (state (.incY q) x y) 65=state q x (y+1) := by
  have f : turns (state (.incY q) x y) 50=(ordinary (start (build q))).load x (y+1) :=
    Stack.writeRight true _ (Stack.count x) (Stack.count y)
  rw [show 65=50+15 by rfl,turns.add,f,changeFormat]
  rfl

theorem decX (n z : Plan) (x y : Nat) :
    turns (state (.decX n z) x y) 65=state (if x=0 then z else n) (x-1) y := by
  have f : turns (state (.decX n z) x y) 50=
      (ordinary (start (build (if x=0 then z else n)))).load (x-1) y := by
    cases x with
    | zero => exact Stack.leftDigit _ _ false 0 (Stack.count y)
    | succ x => exact Stack.leftDigit _ _ true (Stack.count x) (Stack.count y)
  rw [show 65=50+15 by rfl,turns.add,f,changeFormat]
  rfl

theorem decY (n z : Plan) (x y : Nat) :
    turns (state (.decY n z) x y) 65=state (if y=0 then z else n) x (y-1) := by
  have f : turns (state (.decY n z) x y) 50=
      (ordinary (start (build (if y=0 then z else n)))).load x (y-1) := by
    cases y with
    | zero => exact Stack.rightDigit _ _ false (Stack.count x) 0
    | succ y => exact Stack.rightDigit _ _ true (Stack.count x) (Stack.count y)
  rw [show 65=50+15 by rfl,turns.add,f,changeFormat]
  rfl

theorem earlier {q r : Plan} {x y : Nat} (e : turns (state q 0 0) 65=state r x y)
    (h : (build r).frame.present=true) : (build q).frame.present=true := by
  rw [Frame.present,decide_eq_true_eq]
  intro d
  have j : (turns (state q 0 0) 0).ones=[] := by
    simp only [turns,state,Code.load,Frame.load,Stack.count,Action.rep,List.append_nil]
    exact d
  have z := Sample.eventually j 65
  rw [Nat.zero_add,e] at z
  exact Frame.present_at h _ _ z

theorem supplied (q : Plan) : (build q).frame.present=true := by
  induction q with
  | halt =>
    rw [Frame.present,decide_eq_true_eq,ne_eq,List.append_eq_nil_iff,List.append_eq_nil_iff]
    have h := Stack.Cycle.changes (Drift.realizes Stack.still Stack.clear [] rfl) (by decide)
    exact fun d => h d.1.1
  | incX q ih => exact earlier (incX q 0 0) ih
  | incY q ih => exact earlier (incY q 0 0) ih
  | decX n z _ ih => exact earlier (decX n z 0 0) ih
  | decY n z _ ih => exact earlier (decY n z 0 0) ih
  | guardX n _ => exact left_present (build n)
  | guardY n _ => exact right_present (build n)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
