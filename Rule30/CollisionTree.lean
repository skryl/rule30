import Rule30.CollisionPolynomialAlarm
import Rule30.TwoMachine

/-! A finite instruction budget unrolls an arbitrary two-counter table.
At a test the installer emits *both* exits. Each reads the incoming
stack bit with the required polarity. All decisions are evaluated in
Rule 30 by the product gates. No execution trace is supplied. -/
namespace Rule30.Collision.Tree
open Polynomial
abbrev Word := List Bool
variable {Q : Type}

def height : Word → Nat
  | true::w => height w+1
  | _ => 0

def state (i : Q) (x y : Word) : Two.Config Q := ⟨i,height x,height y⟩
def top (w : Word) := w.headD false

def live : Two.Instr Q → Bool
  | .halt => false
  | _ => true

def running (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :=
  live (p (iterateSource (Two.step p) s k).pc)

def leaf (g : Word) (b : Bool) : Poly := [⟨false,g++[b]⟩]

def compile (p : Q → Two.Instr Q) : Nat → Q → Word → Word → Word → Poly
  | 0,i,_,_,g => leaf g (live (p i))
  | k+1,i,x,y,g =>
    match p i with
    | .halt => leaf g false
    | .incX j => compile p k j (true::x) y g
    | .incY j => compile p k j x (true::y) g
    | .decX a b =>
      compile p k a x.tail y (g++[top x]) ++ compile p k b x y (g++[!top x])
    | .decY a b =>
      compile p k a x y.tail (g++[top y]) ++ compile p k b x y (g++[!top y])

def output (g : Word) (b : Bool) := score false (g.all id && b)

theorem one (g : Word) (b : Bool) : value (leaf g b)=output g b := by
  simp [leaf,value,Term.value,output]

theorem branch (g : Word) (c a b : Bool) :
    output (g++[c]) a+output (g++[!c]) b=output g (if c then a else b) := by
  cases c <;> simp [output,score]

theorem head (x : Word) : (height x=0) ↔ top x=false := by
  match x with
  | [] => decide
  | false::_ => exact iff_of_true rfl rfl
  | true::_ => simp [height,top]

theorem pred (x : Word) (h : top x=true) : height x-1=height x.tail := by
  match x with
  | [] => contradiction
  | false::_ => contradiction
  | true::_ => rfl

theorem instructionX (p : Q → Two.Instr Q) (i a b : Q) (h : p i=.decX a b) (x y : Word) :
    Two.step p (state i x y)=if top x then state a x.tail y else state b x y := by
  rw [Two.step,state,h]
  dsimp only
  simp only [head]
  cases c : top x with
  | false => rfl
  | true => rw [pred x c];rfl

theorem instructionY (p : Q → Two.Instr Q) (i a b : Q) (h : p i=.decY a b) (x y : Word) :
    Two.step p (state i x y)=if top y then state a x y.tail else state b x y := by
  rw [Two.step,state,h]
  dsimp only
  simp only [head]
  cases c : top y with
  | false => rfl
  | true => rw [pred y c];rfl

theorem next (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    running p s (k+1)=running p (Two.step p s) k := rfl

theorem computed (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y g : Word) :
    value (compile p k i x y g)=output g (running p (state i x y) k) := by
  induction k generalizing i x y g with
  | zero => exact one g (live (p i))
  | succ k ih =>
    rw [compile]
    cases h : p i with
    | halt =>
      have q : Two.stopped p (state i x y) := h
      rw [one,running,Two.fixed q]
      change output g false=output g (live (p i))
      rw [h];rfl
    | incX j =>
      have e : Two.step p (state i x y)=state j (true::x) y := by rw [Two.step,state,h];rfl
      rw [ih,next,e]
    | incY j =>
      have e : Two.step p (state i x y)=state j x (true::y) := by rw [Two.step,state,h];rfl
      rw [ih,next,e]
    | decX a b =>
      rw [add,ih,ih,branch,next,instructionX p _ _ _ h]
      cases top x <;> rfl
    | decY a b =>
      rw [add,ih,ih,branch,next,instructionY p _ _ _ h]
      cases top y <;> rfl

end Rule30.Collision.Tree
