import Rule30.PentaCounterDefs

/-! The inverse uses the two checked state changes on L and R.
A separate scan broadcasts the recorded answer and relabels every
cell with the chosen successor. -/
namespace Rule30.Penta.Counter
set_option Elab.async false

inductive Rule (Q : Type) where
  | free (wrap : Bool) (out : Bool → Tape Q)
  | fixed (wrap last q t : Bool) (out : Tape Q)

variable {Q : Type}
open Letter Symbol Rule

def Rule.ok (b : Bool) : Rule Q → Bool
  | .free .. => true
  | .fixed _ _ q _ _ => b == q

def Rule.move (b : Bool) : Rule Q → Bool
  | .free .. => b
  | .fixed _ _ _ t _ => t

def Rule.output (b : Bool) : Rule Q → Tape Q
  | .free _ out => out b
  | .fixed _ _ _ _ out => out

def Rule.wrap : Rule Q → Bool
  | .free w _ | .fixed w .. => w

def Rule.last : Rule Q → Bool
  | .free .. => false
  | .fixed _ l .. => l

def keep (a : Symbol Q) (w := false) : Rule Q := free w (fun _ => [a])

def increase (j : Q) (r : Bool) : Cell → Rule Q
  | .value b d => free false (fun _ => run (current j r) b (expand b d))
  | c => keep (current j r c)

def inverse (i : Q) (r : Bool) (b : Bool) : Letter → Rule Q
  | .L => fixed (!b) false b (!b) []
  | .R => fixed (!b) false (!b) b []
  | .U => free (!b) (fun q => [pending i r (.value b (if q then R else L))])
  | .V => free (!b) (fun q => [pending i r (.value b (if q then V else U))])

def restore (i : Q) (r b z : Bool) : Tape Q :=
  if z then [pending i r (.value b L)] else []

def test (i : Q) (r : Bool) : Cell → Rule Q
  | .value b d => inverse i r b d
  | .left => free true (restore i r false)
  | .mid => free true (fun z => [answer i z])
  | .right => free false (restore i r true)

def first (i : Q) (r : Bool) (c : Cell) : Two.Instr Q → Rule Q
  | .incX j => if r then keep (current j r c) else increase j r c
  | .incY j => if r then increase j r c else keep (current j r c)
  | .decX .. => if r then keep (pending i r c) false else test i r c
  | .decY .. => if r then test i r c else keep (pending i r c) true
  | .halt => free false (fun _ => [])

def target : Two.Instr Q → Bool
  | .decY .. => true
  | _ => false

def dest (i : Q) (z : Bool) : Two.Instr Q → Q
  | .decX n j | .decY n j => if z then j else n
  | _ => i

def turnBack : Cell → Bool
  | .value b _ => b
  | _ => false

def second (i : Q) (r : Bool) (c : Cell) (op : Two.Instr Q) : Rule Q :=
  free (if r == target op then turnBack c else !target op)
    (fun z => [current (dest i z op) r c])

def rule (p : Program Q) : Symbol Q → Rule Q
  | .current i r c => first i r c (p i)
  | .pending i r c => second i r c (p i)
  | .answer i z => fixed false true z z (middle (current (dest i z (p i)) (target (p i))))

def controller (p : Program Q) : Controller (Symbol Q) where
  ok b a := (rule p a).ok b
  move b a := (rule p a).move b
  output b a := (rule p a).output b
  wrap a := (rule p a).wrap
  last a := (rule p a).last

theorem legal (p : Program Q) : Legal (controller p) := by
  intro a
  simp only [controller]
  cases rule p a with
  | free => exact fun _ _ => ⟨rfl,rfl,rfl⟩
  | fixed _ _ q _ _ => cases q <;> simp [Rule.ok]

variable {p : Program Q} {a : Symbol Q} {w b t : Bool}

theorem freeScan {g : Bool → Tape Q} (h : rule p a = free w g) (b : Bool) :
    Scan (controller p) w b [a] b (g b) := by
  have e : (controller p).move b a = b := by simp [controller,h,Rule.move]
  have r : Scan (controller p) w ((controller p).move b a) [] b [] := by rw [e]; exact .nil _
  have z := Scan.cons (a:=a) (by simp [controller,h,Rule.wrap])
    (by simp [controller,h,Rule.last]) (by simp [controller,h,Rule.ok]) r
  simpa only [controller,h,Rule.output,List.append_nil] using z

theorem fixedScan {u : Tape Q} (h : rule p a = fixed w false b t u) :
    Scan (controller p) w b [a] t u := by
  have e : (controller p).move b a = t := by simp [controller,h,Rule.move]
  have r : Scan (controller p) w ((controller p).move b a) [] t [] := by rw [e]; exact .nil _
  have z := Scan.cons (q:=b) (a:=a) (by simp [controller,h,Rule.wrap])
    (by simp [controller,h,Rule.last]) (by simp [controller,h,Rule.ok]) r
  simpa only [controller,h,Rule.output,List.append_nil] using z

end Rule30.Penta.Counter
