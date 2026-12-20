import Rule30.BobbinLogicReturnRotateCounter
import Rule30.TwoCM

/-! Compile a conventional two-counter instruction into two calls.
After one exchange Y is the readable counter, so the second call
can test Y or increment X. The next instruction reads X again. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
open Tail (Program)
open Two (Instr)
set_option Elab.async false

variable {Q : Type}
abbrev Store (Q : Type) := Q → Program
abbrev Between (Q : Type) := Q → Bool → Program

def encode (c : Store Q) (s : Two.Config Q) := loaded (c s.pc) s.x s.y

def first : Instr Q → Kind
  | .incY _ => .push
  | .decX _ _ => .pop
  | .halt => .erase
  | _ => .swap

def second : Instr Q → Kind
  | .incX _ => .push
  | .decY _ _ => .pop
  | _ => .swap

def resume (q : Q) (i : Instr Q) (b d : Bool) : Q :=
  match i with
  | .incX r | .incY r => r
  | .decX r z => if b then r else z
  | .decY r z => if d then r else z
  | .halt => q

def enter : Instr Q → Program → Program
  | .halt,_ => blank
  | _,u => u

/-- Finitely many word equations for a finite label set. A fixed
point uses c=f, with no dependence on either counter or fuel. -/
def Routes (p : Q → Instr Q) (c : Store Q) (m : Between Q) (f : Store Q) :=
  (∀q b, Works (code (first (p q))) (c q) b (enter (p q) (m q b))) ∧
  (∀q b d, p q≠.halt →
    Works (code (second (p q))) (m q b) d (f (resume q (p q) b d)))

def relay (p : Q → Instr Q) (f : Store Q) : Between Q :=
  fun q b => install (code (second (p q))) fun d => f (resume q (p q) b d)

def stage (p : Q → Instr Q) (f : Store Q) : Store Q :=
  fun q => install (code (first (p q))) fun b => enter (p q) (relay p f q b)

theorem built (p : Q → Instr Q) (f : Store Q) :
    Routes p (stage p f) (relay p f) f :=
  ⟨fun q b => ready _ (fun i => enter (p q) (relay p f q i)) b,
   fun q b d _ => ready _ (fun i => f (resume q (p q) b i)) d⟩

variable {p : Q → Instr Q} {c f : Store Q} {m : Between Q} {s : Two.Config Q}

theorem stop (h : Routes p c m f) (z : Two.stopped p s) :
    Later (encode c s) ⟨3,[]⟩ := by
  have u := run (k:=first (p s.pc)) s.x s.y (h.1 s.pc (test s.x))
  unfold Two.stopped at z
  rw [z] at u
  exact u

theorem advance (h : Routes p c m f) (a : ¬Two.stopped p s) :
    Later (encode c s) (encode f (Two.step p s)) := by
  rcases s with ⟨q,x,y⟩
  change p q≠.halt at a
  have l := run (k:=first (p q)) x y (h.1 q (test x))
  have r (z n : Nat) := run (k:=second (p q)) z n (h.2 q (test x) (test z) a)
  simp only [Two.step]
  cases e : p q with
  | halt => contradiction
  | incX j =>
    rw [e] at l r
    exact l.trans (r y x)
  | incY j =>
    rw [e] at l r
    exact l.trans (r (y+1) x)
  | decX j k =>
    rw [e] at l r
    cases x <;> exact l.trans (r y _)
  | decY j k =>
    rw [e] at l r
    cases y with
    | zero => exact l.trans (r 0 x)
    | succ y => exact l.trans (r (y+1) x)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
