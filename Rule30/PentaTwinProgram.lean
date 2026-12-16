import Rule30.PentaTwinPack

/-! One fixed finite table. Code none is reserved for the halting
instruction. The report symbol carries neither a label nor any data. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program)
variable {Q : Type}

abbrev Code (Q : Type) := Option Q

def label (p : Program Q) (i : Q) : Code Q :=
  match p i with
  | .halt => none
  | _ => some i

def inst (p : Program Q) : Code Q → Two.Instr Q
  | none => .halt
  | some i => p i

def dest (p : Program Q) (i : Code Q) (z : Bool) : Code Q :=
  match inst p i with
  | .halt => none
  | .incX j | .incY j => label p j
  | .decX k j | .decY k j => label p (if z then j else k)

theorem inst_label (p : Program Q) (i : Q) : inst p (label p i) = p i := by
  unfold label
  cases e : p i <;> simp [inst,e]

theorem label_none (p : Program Q) (i : Q) : label p i = none ↔ p i = .halt := by
  unfold label
  cases p i <;> simp

theorem select (p : Program Q) (s : Two.Config Q) :
    dest p (label p s.pc) (flag s (p s.pc)) = label p (Two.step p s).pc := by
  rw [dest,inst_label]
  unfold Two.step
  cases h : p s.pc with
  | halt => exact ((label_none _ _).2 h).symm
  | incX | incY => rfl
  | decX => by_cases g : s.x = 0 <;> simp [flag,Counter.zero,g]
  | decY => by_cases g : s.y = 0 <;> simp [flag,Counter.zero,g]

inductive Symbol (Q : Type) where
  | stem (i : Code Q) (b : Bool) (c : Option Cell)
  | seed (i : Code Q) (b : Bool) (a : Packet)
  | rim (i : Code Q) (b : Bool)
  | latch (i : Code Q)
  | answer (i : Code Q) (z : Bool)
  deriving DecidableEq, Repr

open Symbol
abbrev Word (Q : Type) := List (Symbol Q)

def alarm : Symbol Q := .answer none false
def stems (i : Code Q) (b : Bool) (u : Lane) : Word Q := u.map (stem i b)
def seeds (i : Code Q) (b : Bool) (w : List Packet) : Word Q := w.map (seed i b)

def wrapped : Symbol Q → Bool
  | stem _ b _ | rim _ b => !b
  | seed _ b _ => b
  | latch _ => true
  | answer .. => false

def final : Symbol Q → Bool
  | answer .. => true
  | _ => false

def ok (p : Program Q) (q : Bool) : Symbol Q → Bool
  | stem i b (some c) => (flow (inst p i) b c).ok q
  | answer _ z => q==z
  | _ => true

def move (p : Program Q) (q : Bool) : Symbol Q → Bool
  | stem i b (some c) => (flow (inst p i) b c).move q
  | _ => q

def output (p : Program Q) (q : Bool) : Symbol Q → Word Q
  | stem i b none => seeds i b (put [])
  | stem i b (some c) => seeds i b (put ((flow (inst p i) b c).output q))
  | seed i b a => stems (dest p i q) b (get b a)
  | rim i false => [seed i false (.one none),answer i q]
  | rim i true => [latch i,seed i true (.one none)]
  | latch i => [rim (dest p i q) true,stem (dest p i q) true none]
  | answer i z => [stem (dest p i z) false none,rim (dest p i z) false]

def controller (p : Program Q) : Controller (Symbol Q) :=
  ⟨ok p,move p,output p,wrapped,final⟩

theorem legal (p : Program Q) : Legal (controller p) := by
  intro a
  cases a with
  | stem i b c =>
    cases c with
    | none => exact fun _ _ => ⟨rfl,rfl,rfl⟩
    | some c =>
      simp only [controller,ok,move,final]
      cases flow (inst p i) b c with
      | free => exact fun _ _ => ⟨rfl,rfl,True.intro⟩
      | jump t => cases t <;> simp [Flow.ok]
  | answer i z => cases z <;> simp [controller,ok]
  | _ => exact fun _ _ => ⟨rfl,rfl,rfl⟩

theorem output_length (p : Program Q) (q : Bool) (a : Symbol Q) :
    ((controller p).output q a).length=2 := by
  change (output p q a).length=2
  cases a with
  | stem i b c => cases c <;> simp only [output,seeds,List.length_map,put_length]
  | seed => simp only [output,stems,List.length_map,get_length]
  | rim i b => cases b <;> rfl
  | _ => rfl

end Rule30.Penta.Twin
