import Rule30.DoubleRelayBobbinTrackTwinBank

/-! A two-counter controller with only nine letters per program label. One shared separator tests parity. Every output has one or two letters, including inert replacements for discarded positions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Twin
open Weave.Counter (Program Move Path Safe)
set_option Elab.async false

/-- Three ordinary bank letters plus the separator, and three
checked bank letters plus the two separator outcomes. -/
inductive Cell (Q : Type) where
  | token (pc : Q) (a : Token)
  | seam (pc : Q)
  | held (pc : Q) (a : Token)
  | report (pc : Q) (zero : Bool)
  deriving DecidableEq, Repr

variable {Q : Type}

def mode : Two.Instr Q → Kind
  | .incX _ | .incY _ => .localStep
  | .decX _ _ | .decY _ _ => .prefix
  | .halt => .halt

def axis : Two.Instr Q → Bool
  | .incX _ | .decX _ _ => true
  | _ => false

def dest (q : Q) (b : Bool) : Two.Instr Q → Q
  | .incX n | .incY n => n
  | .decX n z | .decY n z => if b then z else n
  | .halt => q

def action (p : Program Q) : Cell Q → Kind
  | .token q _ | .seam q => mode (p q)
  | .held _ _ | .report _ _ => .broadcast

def flag (p : Program Q) : Cell Q → Bool
  | .token q a => hit (axis (p q)) a
  | .report _ zero => zero
  | _ => false

def out (p : Program Q) (b : Bool) : Cell Q → List (Cell Q)
  | .token q a =>
    if mode (p q)=.prefix then [.held q (sift (axis (p q)) b a)]
    else (duplicate (axis (p q)) a).map (.token (dest q false (p q)))
  | .seam q =>
    if mode (p q)=.prefix then [.report q b] else [.seam (dest q false (p q))]
  | .held q a => [.token (dest q b (p q)) a]
  | .report q _ =>
    let r := dest q b (p q)
    .seam r :: if b then [.token r (some (axis (p q)))] else []

def controller (p : Program Q) : Controller (Cell Q) := ⟨action p,flag p,out p⟩

theorem nonempty (p : Program Q) (x : Cell Q) (b : Bool)
    (_h : (controller p).kind x≠.halt) : (controller p).output b x≠[] := by
  cases x <;> simp [controller,out,duplicate] <;> split <;> simp <;> split <;> simp

theorem small (p : Program Q) (x : Cell Q) (b : Bool) :
    ((controller p).output b x).length≤2 := by
  cases x <;> simp [controller,out,duplicate] <;> split <;> simp <;> split <;> simp

def load (q : Q) (u v : Bank) : List (Cell Q) :=
  u.map (.token q) ++ .seam q :: v.map (.token q)

def checked (q : Q) (u v : Bank) (b : Bool) : List (Cell Q) :=
  u.map (.held q) ++ .report q b :: v.map (.held q)

def initial (s : Two.Config Q) : Bank :=
  List.replicate (2^s.x) (some true) ++ List.replicate (2^s.y) (some false)

def compact (s : Two.Config Q) := load s.pc (initial s) (initial s)

theorem compact_length (s : Two.Config Q) : (compact s).length=2*(2^s.x+2^s.y)+1 := by
  simp only [compact,load,initial,List.length_append,List.length_map,List.length_replicate,
    List.length_cons]
  omega

theorem active (q : Q) (u v : Bank) : load q u v≠[] := by simp [load]

theorem present (s : Two.Config Q) : compact s≠[] := active _ _ _

theorem loadedKind (p : Program Q) (q : Q) (u v : Bank) :
    kind (controller p) (load q u v)=mode (p q) := by cases u <;> rfl

theorem checkedKind (p : Program Q) (q : Q) (u v : Bank) (b : Bool) :
    kind (controller p) (checked q u v b)=.broadcast := by cases u <;> rfl

theorem flags (p : Program Q) (q : Q) (u v : Bank) :
    count (controller p) (load q u v)=size (axis (p q)) u+size (axis (p q)) v := by
  have f (x : Bank) :
      ((x.map (Cell.token q)).filter (controller p).flag).length=size (axis (p q)) x := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      rw [List.map_cons,List.filter_cons,size_cons]
      rw [show (controller p).flag (.token q a)=hit (axis (p q)) a from rfl]
      cases hit (axis (p q)) a <;> simp [ih]
  rw [count,load,List.filter_append,List.filter_cons,
    show (controller p).flag (.seam q)=false from rfl,if_neg (by decide),
    List.length_append,f,f]

theorem ready (p : Program Q) (q : Q) (u v : Bank)
    (h : size (axis (p q)) u=size (axis (p q)) v) :
    Ready (controller p) (load q u v) := by
  rw [Ready,loadedKind,flags,h]
  refine ⟨active _ _ _,?_,fun _ => by omega,?_⟩
  · intro x a
    simp only [load,List.mem_append,List.mem_map,List.mem_cons] at a
    rcases a with ⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩ <;> rfl
  intro e
  cases t : p q <;> rw [t] at e <;> contradiction

end Rule30.DoubleRelay.Bobbin.Track.Twin
